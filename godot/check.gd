class_name Check
## TigerStyle assertions that stay on in release builds.
## A failed check logs an error (QA treats any error as a failed run) and counts it.

static var failures: int = 0


static func that(ok: bool, what: String) -> bool:
	if not ok:
		failures += 1
		push_error("CHECK FAILED: " + what)
	return ok
