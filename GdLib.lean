/-! GdLib: the trusted base gd2lean output stands on (like Aeneas's Primitives). Kept tiny on purpose.
GDScript float is modelled as F := Rat: exact real arithmetic on the rationals, so proofs say nothing about float
rounding (z3/jump.py's co-simulation against Godot measures that gap on the real build). Engine maths that needs square
roots (length, normalized, move_toward) is opaque: a proof that uses it holds for every implementation. -/

abbrev F := Rat

structure Vec2 where
  x : F
  y : F
  deriving Inhabited

structure Vec3 where
  x : F
  y : F
  z : F
  deriving Inhabited

def Vec2.zero : Vec2 := ⟨0, 0⟩
def Vec3.zero : Vec3 := ⟨0, 0, 0⟩
instance : HMul Vec3 F Vec3 := ⟨fun v k => ⟨v.x * k, v.y * k, v.z * k⟩⟩

opaque Vec2.length : Vec2 → F
opaque Vec3.length : Vec3 → F
opaque Vec3.normalized : Vec3 → Vec3
opaque Vec3.move_toward : Vec3 → Vec3 → F → Vec3

def maxf (a b : F) : F := if a ≤ b then b else a
def minf (a b : F) : F := if a ≤ b then a else b
def absf (a : F) : F := if 0 ≤ a then a else -a
def clampf (v lo hi : F) : F := minf (maxf v lo) hi
def is_finite (_ : F) : Bool := true
