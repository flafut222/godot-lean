#!/usr/bin/env python3
"""gd2lean: translate a typed, pure GDScript class (godot/movement.gd style) into Lean 4, so proofs run on the
code you ship and there is one codebase (the Aeneas idea: extract the real program, prove it equal to a neat
spec, prove things about the neat spec). The GDScript is rewritten line by line into Python syntax, parsed with Python's own `ast`, and emitted as Lean
`Id.run do` code that mirrors the source statement for statement:
  class fields -> a Lean structure; methods -> functions that take `self` and return the new `self` (state passing,
  as Aeneas does for &mut); `enum` -> an inductive; inner classes -> structures; `Check.that(c, msg)` -> `ok := ok && c`,
  so every TigerStyle assertion becomes a theorem to prove ("ok stays true"); float -> F (= Rat, see GdLib.lean: real
  arithmetic, float rounding is the trusted gap, covered by co-simulation); engine maths with square roots
  (length, normalized, move_toward) -> opaque functions, i.e. proofs hold for any implementation of them.
A method the subset can't express is emitted as `opaque` and named in the summary line, never silently dropped.
usage: gd2lean.py <file.gd> <out.lean>
"""
import ast, hashlib, re, sys
from pathlib import Path

TYPES = {"float": "F", "int": "Int", "bool": "Bool", "Vector2": "Vec2", "Vector3": "Vec3", "String": "String",
         "void": "Unit"}
BUILTIN = {"maxf": "maxf", "minf": "minf", "absf": "absf", "clampf": "clampf", "is_finite": "is_finite",
           "Vector2": "Vec2.mk", "Vector3": "Vec3.mk"}
CONSTS = {("Vector3", "ZERO"): "Vec3.zero", ("Vector2", "ZERO"): "Vec2.zero"}
LEAN_KW = {"from", "at", "fun", "end", "then", "do", "by", "have", "show", "with", "open", "in", "let", "where",
           "instance", "class", "structure", "def", "theorem", "match", "if", "else", "return", "for", "mut", "type"}


PY_KW = r"\b(from|import|del|global|with|yield|lambda|try|except|finally|raise|nonlocal|async|await|assert|is|None|True|False)\b"


def ident(n):
    n = n.removesuffix("__kw")
    return f"«{n}»" if n in LEAN_KW else n


def to_python(src):
    """GDScript -> Python text with the same tree shape. Returns (text, enums, cls, static set)."""
    enums, out, static, match_stack = {}, [], set(), []
    cls = None
    for raw in src.splitlines():
        line = raw.rstrip()
        s = line.lstrip("\t")
        ind = len(line) - len(s)
        if not s or s.startswith("#"):
            out.append("")
            continue
        while match_stack and ind <= match_stack[-1]:
            match_stack.pop()
        m = re.match(r"class_name (\w+)", s)
        if m:
            cls = m[1]; out.append(""); continue
        if s.startswith("extends "):
            out.append(""); continue
        m = re.match(r"enum (\w+)\s*\{(.*)\}", s)
        if m:
            enums[m[1]] = [v.strip() for v in m[2].split(",") if v.strip()]
            out.append(""); continue
        if match_stack and ind == match_stack[-1] + 1 and s.endswith(":"):
            pats = s[:-1].split("#")[0]
            s = "case " + " | ".join(p.strip() for p in pats.split(",")) + ":"
        else:
            m = re.match(r"static func (\w+)", s)
            if m:
                static.add(m[1]); s = s.replace("static func", "def", 1)
            s = re.sub(r"^func ", "def ", s)
            s = re.sub(r"^(?:var|const) (\w+)\s*:=", r"\1: _infer =", s)
            s = re.sub(r"^(?:var|const) (\w+)\s*:", r"\1:", s)
            if re.match(r"match .*:$", s):
                match_stack.append(ind)
        out.append("\t" * ind + re.sub(PY_KW, r"\1__kw", s))  # GDScript names that are Python keywords
    return "\n".join(out), enums, cls, static


class Emit:
    def __init__(self, tree, enums, cls, src_name):
        self.enums, self.cls, self.src_name = enums, cls, src_name
        self.consts, self.fields, self.inner, self.methods = {}, {}, {}, {}
        for node in tree.body:
            if isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name):
                nm = node.target.id
                (self.consts if nm.isupper() else self.fields)[nm] = node
            elif isinstance(node, ast.ClassDef):
                self.inner[node.name] = [n for n in node.body if isinstance(n, ast.AnnAssign)]
            elif isinstance(node, ast.FunctionDef):
                self.methods[node.name] = node
        self.mut = {n for n, f in self.methods.items() if self._writes_self(f)}
        changed = True
        while changed:  # calling a self-writing method writes self too
            changed = False
            for n, f in self.methods.items():
                if n not in self.mut and any(isinstance(c, ast.Call) and isinstance(c.func, ast.Name) and c.func.id in self.mut
                                             for c in ast.walk(f)):
                    self.mut.add(n); changed = True
        self.opaque = []

    def _writes_self(self, f):
        for n in ast.walk(f):
            if isinstance(n, (ast.Assign, ast.AugAssign, ast.AnnAssign)):
                t = n.targets[0] if isinstance(n, ast.Assign) else n.target
                while isinstance(t, ast.Attribute):
                    t = t.value
                if isinstance(t, ast.Name) and t.id in self.fields and not (isinstance(n, ast.AnnAssign)):
                    return True
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and isinstance(n.func.value, ast.Name) \
                    and n.func.value.id == "Check":
                return True
        return False

    # ---------- types and expressions
    def ty(self, a):
        if a is None:
            return "_"
        if isinstance(a, ast.Name):
            n = a.id
            if n in TYPES:
                return TYPES[n]
            if n in self.enums or n in self.inner:
                return f"{self.cls}.{n}"
        raise NotImplementedError(f"type {ast.dump(a)}")

    def ex(self, e, loc):
        X = lambda x: self.ex(x, loc)
        if isinstance(e, ast.Constant):
            if isinstance(e.value, bool):
                return "true" if e.value else "false"
            if isinstance(e.value, float):
                return f"({e.value!r} : F)"
            if isinstance(e.value, int):
                return str(e.value)
            raise NotImplementedError("string value")
        if isinstance(e, ast.Name):
            n = e.id
            if n in ("true", "false"):
                return n
            if n in loc:
                return ident(n)
            if n in self.fields:
                return f"self.{ident(n)}"
            if n in self.consts:
                return f"{self.cls}.{n}"
            raise NotImplementedError(f"name {n}")
        if isinstance(e, ast.Attribute):
            if isinstance(e.value, ast.Name) and e.value.id in self.enums:
                return f"{self.cls}.{e.value.id}.{e.attr}"
            if isinstance(e.value, ast.Name) and (e.value.id, e.attr) in CONSTS:
                return CONSTS[(e.value.id, e.attr)]
            return f"({X(e.value)}).{ident(e.attr)}"
        if isinstance(e, ast.UnaryOp):
            op = {ast.USub: "-", ast.Not: "!"}[type(e.op)]
            return f"({op}{X(e.operand)})"
        if isinstance(e, ast.BinOp):
            op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/"}[type(e.op)]
            return f"({X(e.left)} {op} {X(e.right)})"
        if isinstance(e, ast.BoolOp):
            op = " && " if isinstance(e.op, ast.And) else " || "
            return "(" + op.join(X(v) for v in e.values) + ")"
        if isinstance(e, ast.Compare):
            assert len(e.ops) == 1
            a, b = X(e.left), X(e.comparators[0])
            o = type(e.ops[0])
            if o in (ast.Eq, ast.NotEq):
                return f"({a} {'==' if o is ast.Eq else '!='} {b})"
            op = {ast.Lt: "<", ast.LtE: "≤", ast.Gt: ">", ast.GtE: "≥"}[o]
            return f"(decide ({a} {op} {b}))"
        if isinstance(e, ast.IfExp):
            return f"(if {X(e.test)} then {X(e.body)} else {X(e.orelse)})"
        if isinstance(e, ast.Call):
            args = " ".join(X(a) for a in e.args)
            if isinstance(e.func, ast.Name):
                n = e.func.id
                if n in BUILTIN:
                    return f"({BUILTIN[n]} {args})"
                if n in self.methods:
                    if n in self.mut:
                        raise NotImplementedError(f"self-writing call {n} inside an expression")
                    return f"({self.cls}.{ident(n)} self {args})".replace("  ", " ")
                raise NotImplementedError(f"call {n}")
            if isinstance(e.func, ast.Attribute):  # v.length(), v.move_toward(t, d): Lean dot notation on the type
                return f"(({X(e.func.value)}).{e.func.attr} {args})".replace(" )", ")")
        raise NotImplementedError(ast.dump(e)[:80])

    # ---------- statements
    def assign(self, t, val, loc, ind, decl=False):
        P = "  " * ind
        if isinstance(t, ast.Name):
            if decl or (t.id not in loc and t.id not in self.fields):
                loc.add(t.id)
                return [f"{P}let mut {ident(t.id)} := {val}"]
            if t.id in loc:
                return [f"{P}{ident(t.id)} := {val}"]
            return [f"{P}self := {{ self with {ident(t.id)} := {val} }}"]
        if isinstance(t, ast.Attribute):  # v.y = e  ->  v := { v with y := e }, nested as deep as it goes
            return self.assign(t.value, f"{{ {self.ex(t.value, loc)} with {ident(t.attr)} := {val} }}", loc, ind)
        raise NotImplementedError("assign target")

    def call_stmt(self, c, loc, ind, ret_var=None):
        P = "  " * ind
        f = c.func
        if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name) and f.value.id == "Check":
            return [f"{P}self := {{ self with ok := self.ok && {self.ex(c.args[0], loc)} }}"]
        if isinstance(f, ast.Name) and f.id in self.mut:
            args = " ".join(self.ex(a, loc) for a in c.args)
            fn = f"{self.cls}.{ident(f.id)} self {args}".rstrip()
            if self.methods[f.id].returns is not None and self.ty(self.methods[f.id].returns) != "Unit":
                lines = [f"{P}let (r, s) := {fn}", f"{P}self := s"]
                if ret_var is not None:
                    lines += self.assign(ret_var, "r", loc, ind)
                return lines
            return [f"{P}self := {fn}"]
        raise NotImplementedError("statement call")

    def block(self, body, loc, ind, ret_unit, mut):
        out = []
        for s in body:
            out += self.stmt(s, set(loc) if False else loc, ind, ret_unit, mut)
        return out or ["  " * ind + "pure ()"]

    def stmt(self, s, loc, ind, ret_unit, mut):
        P = "  " * ind
        if isinstance(s, ast.Pass):
            return [f"{P}pure ()"]
        if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call):
            return self.call_stmt(s.value, loc, ind)
        if isinstance(s, ast.AnnAssign):
            if isinstance(s.value, ast.Call) and isinstance(s.value.func, ast.Name) and s.value.func.id in self.mut:
                loc.add(s.target.id)
                return [f"{P}let mut {ident(s.target.id)} := default"] + self.call_stmt(s.value, loc, ind, s.target)
            return self.assign(s.target, self.ex(s.value, loc), loc, ind, decl=True)
        if isinstance(s, ast.Assign):
            if isinstance(s.value, ast.Call) and isinstance(s.value.func, ast.Name) and s.value.func.id in self.mut:
                return self.call_stmt(s.value, loc, ind, s.targets[0])
            return self.assign(s.targets[0], self.ex(s.value, loc), loc, ind)
        if isinstance(s, ast.AugAssign):
            op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(s.op)]
            return self.assign(s.target, f"({self.ex(s.target, loc)} {op} {self.ex(s.value, loc)})", loc, ind)
        if isinstance(s, ast.Return):
            v = self.ex(s.value, loc) if s.value is not None else None
            if mut:
                return [f"{P}return ({v}, self)" if v and not ret_unit else f"{P}return self"]
            return [f"{P}return {v}"]
        if isinstance(s, ast.If):
            out = [f"{P}if {self.ex(s.test, loc)} then"] + self.block(s.body, set(loc), ind + 1, ret_unit, mut)
            if s.orelse:
                out += [f"{P}else"] + self.block(s.orelse, set(loc), ind + 1, ret_unit, mut)
            return out
        if isinstance(s, ast.Match):
            out = [f"{P}match {self.ex(s.subject, loc)} with"]
            for c in s.cases:
                pats = c.pattern.patterns if isinstance(c.pattern, ast.MatchOr) else [c.pattern]
                ps = []
                for p in pats:
                    if isinstance(p, ast.MatchAs) and p.pattern is None:
                        ps.append("_")
                    else:
                        ps.append(self.ex(p.value, loc))
                out += [f"{P}| {' | '.join(ps)} =>"] + self.block(c.body, set(loc), ind + 1, ret_unit, mut)
            pats_all = [p for c in s.cases for p in (c.pattern.patterns if isinstance(c.pattern, ast.MatchOr) else [c.pattern])]
            wild = any(isinstance(p, ast.MatchAs) and p.pattern is None for p in pats_all)
            names = {p.value.attr for p in pats_all if isinstance(p, ast.MatchValue) and isinstance(p.value, ast.Attribute)}
            if not wild and not any(set(v) <= names for v in self.enums.values()):
                out += [f"{P}| _ => pure ()"]  # GDScript: no arm matched, nothing happens
            return out
        raise NotImplementedError(type(s).__name__)

    def method(self, name, f):
        params = [a for a in f.args.args]
        loc = {a.arg for a in params}
        rt = self.ty(f.returns) if f.returns is not None else "Unit"
        mut = name in self.mut
        ret = (f"{self.cls}" if rt == "Unit" else f"({rt} × {self.cls})") if mut else rt
        sig = " ".join(f"({ident(a.arg)} : {self.ty(a.annotation)})" for a in params)
        doc = ast.get_docstring(f)
        lines = [f"def {self.cls}.{ident(name)} (self : {self.cls}) {sig} : {ret} := Id.run do".replace("  ", " ")]
        lines += ["  let mut self := self"] if mut else []
        body = self.block(f.body, loc, 1, rt == "Unit", mut)
        lines += body
        if mut and rt == "Unit":
            lines.append("  return self")
        return lines

    def emit(self, sha):
        C = self.cls
        o = [f"-- GENERATED by gd2lean/gd2lean.py from {self.src_name} (sha256 {sha[:16]}). Do not edit:",
             "-- change the GDScript and re-run ./check.sh.", "import GdLib", "set_option maxRecDepth 4000", "set_option linter.unusedVariables false",
             ""]
        for en, vals in self.enums.items():
            o += [f"inductive {C}.{en} where"] + [f"  | {v}" for v in vals] + ["  deriving DecidableEq, Repr, Inhabited", ""]
        for nm, n in self.consts.items():
            try:
                o.append(f"def {C}.{nm} : {self.ty(n.annotation) if not (isinstance(n.annotation, ast.Name) and n.annotation.id == '_infer') else 'F'} := {self.ex(n.value, set())}")
            except NotImplementedError as err:
                o.append(f"-- const {nm} not translated ({err})")
        o.append("")
        for cn, fs in self.inner.items():
            o += [f"structure {C}.{cn} where"] + [f"  {ident(f.target.id)} : {self.ty(f.annotation)} := {self.ex(f.value, set())}" for f in fs]
            o += ["  deriving Inhabited", ""]
        o += [f"structure {C} where"]
        for nm, f in self.fields.items():
            o.append(f"  {ident(nm)} : {self.ty(f.annotation)} := {self.ex(f.value, set()).replace('self.', '')}")
        o += ["  ok : Bool := true   -- every Check.that so far held", "  deriving Inhabited", ""]
        done, order = [], []
        def visit(n):  # callees first: GDScript allows any order, Lean doesn't
            if n in order: return
            order.append(None)
            for c in ast.walk(self.methods[n]):
                if isinstance(c, ast.Call) and isinstance(c.func, ast.Name) and c.func.id in self.methods and c.func.id != n:
                    visit(c.func.id)
            order.remove(None); order.append(n)
        for n in self.methods: visit(n)
        for nm in order:
            f = self.methods[nm]
            try:
                o += self.method(nm, f) + [""]
                done.append(nm)
            except (NotImplementedError, KeyError, AssertionError) as err:
                self.opaque.append(f"{nm} ({str(err)[:40]})")
                o += [f"-- {nm}: outside the gd2lean subset ({str(err)[:60]}); opaque, so no proof may depend on its body",
                      f"opaque {C}.{ident(nm)}_opaque : Unit", ""]
        return "\n".join(o), done


def main():
    src_path, out_path = Path(sys.argv[1]), Path(sys.argv[2])
    src = src_path.read_text()
    py, enums, cls, _ = to_python(src)
    tree = ast.parse(py)
    e = Emit(tree, enums, cls, src_path.as_posix())
    text, done = e.emit(hashlib.sha256(src.encode()).hexdigest())
    out_path.write_text(text + "\n")
    print(f"GD2LEAN {cls}: {len(done)} methods translated ({', '.join(done)}), {len(e.opaque)} opaque"
          f"{' (' + '; '.join(e.opaque) + ')' if e.opaque else ''}, {len(e.fields)} fields, {len(e.consts)} consts -> {out_path.name}")


if __name__ == "__main__":
    main()
