extends SceneTree
## Co-simulation for z3/jump.py: runs the real Movement at random dt and prints what the transcription
## predicts. Lines: "APEX dt release_tick apex_m" (release_tick -1 = held) and "COYOTE dt last_jump_tick".
## usage: godot --headless --path godot -s res://cosim.gd -- --n=200 > cosim.txt

func _initialize() -> void:
	var n := 200
	for a in OS.get_cmdline_user_args():
		if a.begins_with("--n="): n = int(a.trim_prefix("--n="))
	var rng := RandomNumberGenerator.new()
	rng.seed = 6
	var dts := [1.0 / 60.0, 1.0 / 75.0, 1.0 / 144.0, 1.0 / 165.0, 0.1, 0.001]
	for i in n:
		dts.append(rng.randf_range(0.001, 0.1))
	for dt: float in dts:
		print("APEX %.12f -1 %.12f" % [dt, _apex(dt, 1 << 30)])
		for r in [0, 1, 2, rng.randi_range(3, int(Movement.JUMP_SPEED / (Movement.GRAVITY * dt)) + 1)]:
			print("APEX %.12f %d %.12f" % [dt, r, _apex(dt, r)])
		print("COYOTE %.12f %d" % [dt, _coyote(dt)])
	quit()


func _intent(jump: bool, held: bool) -> Movement.Intent:
	var it := Movement.Intent.new()
	it.jump = jump
	it.jump_held = held
	return it


## Jump from the floor, holding jump for `release` ticks (the press tick counts); peak height above takeoff.
func _apex(dt: float, release: int) -> float:
	var m := Movement.new()
	m.tick(_intent(true, release > 0), Vector3.ZERO, true, dt)
	assert(m.state == Movement.State.JUMP)
	var y := m.velocity.y * dt
	var top := y
	var t := 1
	while m.velocity.y > 0.0:
		m.tick(_intent(false, t < release), Vector3.ZERO, false, dt)
		y += m.velocity.y * dt
		top = maxf(top, y)
		t += 1
	return top


## Walk off a ledge (airborne tick 0 enters FALL), press jump on airborne tick k; the largest k that still jumps.
func _coyote(dt: float) -> int:
	var last := 0
	for k in range(1, int(0.2 / dt) + 2):
		var m := Movement.new()
		m.tick(_intent(false, false), Vector3.ZERO, true, dt)
		m.tick(_intent(false, false), Vector3.ZERO, false, dt)
		assert(m.state == Movement.State.FALL)
		for t in range(1, k):
			m.tick(_intent(false, false), Vector3.ZERO, false, dt)
		m.tick(_intent(true, true), Vector3.ZERO, false, dt)
		if m.state == Movement.State.JUMP:
			last = k
	return last
