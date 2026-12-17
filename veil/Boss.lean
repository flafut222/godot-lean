module

public import Veil

/-
A boss fight with a mount, as one transition system: a big beast that stomps (the boss), a second one the player
has tamed and can ride (the steed), and the player's life and ride logic (hit, hurt, dead, mount, ride, dismount,
invulnerability after a hit). Hand-written from the GDScript of our game's boss and player nodes (gd2lean doesn't
extract node code yet). One action = one physics tick of one node, or the player's hit, in any interleaving.
Time is in physics ticks. The AnimationPlayer runs in physics, so a one-shot clip advances one tick at the start of
its owner's tick, and `current_animation` reads "" once it has ended (Godot 4: playing ? assigned : "").
Geometry (notice, reach, facing, leash, stomp radius, steering) is the environment's free choice each tick, so the
proofs hold on any level. Run: veil/check.sh
-/

veil module Boss

set_option maxHeartbeats 4000000

enum bst = {b_idle, b_walk, b_run, b_turn, b_attack, b_hit, b_dead}
enum lifest = {l_ok, l_hurt, l_dead}             -- player.life "", "hurt", "dead"
enum ridest = {r_foot, r_mount, r_ride, r_dismount}   -- player.ride "", "mount", "ride", "dismount"

param POISE : Nat     -- HIT_POISE
param ATK : Nat       -- attack clip length
param SLAM : Nat      -- slam_t, measured from the clip (_measure_slam: 0 < slam < n)
param HITLEN : Nat    -- hit clip length
param DEADT : Nat     -- boss DEAD_TIME
param COOL : Nat      -- COOLDOWN
param BHP : Nat       -- boss MAX_HEALTH
param PDMG : Nat      -- the player's hit
param PHP : Nat       -- player MAX_HEALTH
param SDMG : Nat      -- STOMP_DAMAGE
param HURT : Nat      -- player HURT_TIME
param INV : Nat       -- player INVULN_TIME
param PDEAD : Nat     -- player DEAD_TIME
param RIDE : Nat      -- mount / dismount length

-- the boss
individual st : bst
individual apos : Nat          -- ticks into the current one-shot clip (attack, hit)
individual hp : Nat
individual poise : Nat
individual cool : Nat
individual dead_left : Nat
individual stomped : Bool
-- the steed
individual tst : bst
individual tapos : Nat
individual tcool : Nat
individual tstomped : Bool
individual rider : Bool        -- _rider != null
individual cmd_stomp : Bool
-- player
individual life : lifest
individual life_left : Nat
individual invuln : Nat
individual php : Nat
individual ride : ridest
individual ride_t : Nat
individual die_after : Bool    -- _die_after_ride
-- ghosts (spec only)
individual since_hit : Nat     -- ticks since the boss's last hit reaction, saturating at POISE
individual was_hit : Bool
individual stomps_now : Nat    -- the boss's stomps since its attack began
individual hurt_age : Nat      -- player ticks spent hurt, saturating at HURT + 1
individual inv_age : Nat       -- player ticks since invulnerability began, saturating at INV + 1

#gen_state

assumption [clips] 1 ≤ SLAM ∧ SLAM < ATK ∧ 1 ≤ POISE ∧ 1 ≤ DEADT ∧ 1 ≤ HURT ∧ 1 ≤ PDEAD ∧ 1 ≤ RIDE
  ∧ 1 ≤ PDMG ∧ 1 ≤ SDMG ∧ 1 ≤ BHP ∧ 1 ≤ PHP

after_init {
  st := b_idle; apos := 0; hp := BHP; poise := 0; cool := 0; dead_left := 0; stomped := false
  tst := b_idle; tapos := 0; tcool := 0; tstomped := false; rider := false; cmd_stomp := false
  life := l_ok; life_left := 0; invuln := 0; php := PHP; ride := r_foot; ride_t := 0; die_after := false
  since_hit := POISE; was_hit := false; stomps_now := 0; hurt_age := 0; inv_age := 0
}

-- player.take_hit: a rider stays seated with no hurt state and gets INVULN_TIME; killed, it gets off
-- first (now if riding, after the mount if mounting) and dies on the ground.
procedure take_hit (n : Nat) {
  if life ≠ l_dead ∧ invuln = 0 then
    php := php - n
    invuln := INV
    inv_age := 0
    if ride ≠ r_foot then
      if php = 0 then
        die_after := true
        if ride = r_ride then
          ride := r_dismount
          ride_t := 0
    else
      if php = 0 then
        life := l_dead
        life_left := PDEAD
        invuln := 0
      else
        life := l_hurt
        life_left := HURT
        hurt_age := 0
}

-- boss._die
procedure boss_die {
  st := b_dead
  dead_left := DEADT
  apos := 0
}

-- boss.take_damage (melee, an arrow with flinch = crit, or the steed's stomp with flinch).
procedure boss_hit (n : Nat) (flinch : Bool) {
  if st ≠ b_dead then
    hp := hp - n
    if hp = 0 then
      boss_die
    else
      if flinch ∧ st ≠ b_attack ∧ poise = 0 then
        assert (¬was_hit ∨ since_hit ≥ POISE)   -- no stun-lock: hit reactions at least HIT_POISE apart
        poise := POISE
        st := b_hit
        apos := 0
        was_hit := true
        since_hit := 0
}

-- The boss's _physics_process.
procedure boss_clocks {
  if (st = b_attack ∧ apos < ATK) ∨ (st = b_hit ∧ apos < HITLEN) then
    apos := apos + 1
  cool := cool - 1
  poise := poise - 1
  since_hit := if since_hit < POISE then since_hit + 1 else POISE
}

-- Its branches are separate actions, each with a `require` on its pre-state (exact: the branches are disjoint).
-- After the clip advances, a one-shot clip still playing (attack before its end, hit) makes the tick return early.
action boss_tick_dead {
  require st = b_dead
  boss_clocks
  dead_left := dead_left - 1
  if dead_left = 0 then
    hp := BHP
    st := b_idle
    cool := COOL
}

-- Mid-clip: the stomp fires once the clip passes the slam frame (inStomp: the player is in reach of it).
action boss_tick_busy (inStomp : Bool) {
  require (st = b_attack ∧ apos + 1 < ATK) ∨ (st = b_hit ∧ apos + 1 < HITLEN)
  boss_clocks
  if st = b_attack ∧ ¬stomped ∧ apos ≥ SLAM then
    stomped := true
    stomps_now := stomps_now + 1
    if inStomp then
      take_hit SDMG
}

-- Free to choose: near: d < notice; reach: in stomp reach (on foot d <= reach, a rider by the ridden body);
-- facing: within 0.35 rad; homeFar: home_d > 0.5 m; leashOk: the step stays within leash; blocked: the step runs
-- into the steed (_blocked undoes only the step; against a ridden steed it attacks once its cooldown is 0).
action boss_tick (near reach facing homeFar leashOk blocked : Bool) {
  require st ≠ b_dead ∧ ¬((st = b_attack ∧ apos + 1 < ATK) ∨ (st = b_hit ∧ apos + 1 < HITLEN))
  boss_clocks
  assert (st = b_attack → stomped)    -- an attack that ran to its end has stomped
  if life = l_dead then
    hp := BHP
  let mut want := b_idle
  if near ∧ life ≠ l_dead then
    if reach ∧ facing ∧ cool = 0 then
      want := b_attack
    else
      if ¬reach ∧ facing then
        want := b_walk
  else
    if homeFar then
      want := b_walk
  if want = b_walk ∧ ¬leashOk then
    want := b_idle
  if blocked ∧ want = b_walk then
    want := if ride ≠ r_foot ∧ life ≠ l_dead ∧ cool = 0 then b_attack else b_idle
  if want ≠ st ∨ want = b_attack then
    st := want
    if want = b_attack then
      cool := COOL + ATK
      stomped := false
      stomps_now := 0
      apos := 0
}

-- The player's hit on the boss: melee on foot, or an arrow (from the saddle too, and one in flight lands whatever
-- the player does next, so no guard). flinch: melee or a critical arrow; a plain arrow doesn't flinch.
action player_hits (flinch : Bool) {
  boss_hit PDMG flinch
}

-- The steed's _physics_process → _ride. wish: |wish| > 0.2; cone: within STEER_CONE; wall: pressed
-- into the field wall or blocked by the boss; hitsBoss: the boss's box is within stomp reach at the slam
-- (a ridden stomp hurts it, with the hit clip).
action steed_tick (wish run cone wall hitsBoss : Bool) {
  if tst = b_attack ∧ tapos < ATK then
    tapos := tapos + 1
  tcool := tcool - 1
  if tst = b_attack ∧ tapos < ATK ∧ ¬tstomped ∧ tapos ≥ SLAM then
    tstomped := true
    if rider ∧ hitsBoss then
      boss_hit SDMG true
  if ¬(tst = b_attack ∧ tapos < ATK) then
    assert (tst = b_attack → tstomped)
    if rider ∧ cmd_stomp ∧ tcool = 0 then
      cmd_stomp := false
      tst := b_attack
      tstomped := false
      tcool := ATK + 1
      tapos := 0
    else
      cmd_stomp := false
      if rider ∧ wish then
        if cone then
          tst := if wall then b_idle else (if run then b_run else b_walk)
        else
          tst := b_turn
      else
        tst := b_idle
}

-- The player's _physics_process: _invuln counts down first on every tick (the fix for invuln_ends below), then
-- _ride_tick while mounted, else _life_tick, else _mount_tick (E pressed with the steed in range: pressE). Riding: attack sets the stomp command, E gets off
-- once the steed isn't mid-stomp (the 2.5 s E buffer is folded into pressE).
action player_tick (pressE attack : Bool) {
  if life = l_hurt then
    hurt_age := if hurt_age ≤ HURT then hurt_age + 1 else hurt_age
  if invuln > 0 then
    inv_age := if inv_age ≤ INV then inv_age + 1 else inv_age
  invuln := invuln - 1
  if ride ≠ r_foot then
    ride_t := if ride_t < RIDE then ride_t + 1 else RIDE
    if ride = r_mount then
      if ride_t ≥ RIDE then
        ride := r_ride
        ride_t := 0
        if die_after then
          ride := r_dismount
    else
      if ride = r_ride then
        if attack then
          cmd_stomp := true
        if pressE ∧ tst ≠ b_attack then
          ride := r_dismount
          ride_t := 0
      else
        if ride_t ≥ RIDE then
          ride := r_foot
          rider := false
          if die_after then
            die_after := false
            life := l_dead
            life_left := PDEAD
  else
    if life ≠ l_ok then
      life_left := life_left - 1
      if life_left = 0 then
        if life = l_dead then
          php := PHP
          life := l_ok
          invuln := INV
          inv_age := 0
        else
          life := l_ok
    else
      if pressE ∧ tst ≠ b_attack ∧ tst ≠ b_hit ∧ ¬rider then
        ride := r_mount
        ride_t := 0
        rider := true
        cmd_stomp := false
}

-- Proved for every parameter value by #check_invariants (SMT), and model-checked on small instances.
safety [steed_never_down] tst ≠ b_dead ∧ tst ≠ b_hit
safety [rider_matches] rider ↔ ride ≠ r_foot
safety [one_stomp] stomps_now ≤ 1
invariant [stomp_count] (stomped ↔ stomps_now = 1)
invariant [poise_window] was_hit → poise + since_hit ≥ POISE
invariant [since_cap] since_hit ≤ POISE
invariant [stomp_done] st = b_attack ∧ apos ≥ SLAM → stomped
invariant [apos_cap] st = b_attack → apos ≤ ATK
invariant [tstomp_done] tst = b_attack ∧ tapos ≥ SLAM → tstomped
invariant [tapos_cap] tst = b_attack → tapos ≤ ATK
invariant [dead_timer] st = b_dead → dead_left ≥ 1
invariant [hp_dead] st ≠ b_dead → hp ≥ 1
safety [rider_alive] ride ≠ r_foot → life = l_ok
safety [killed_gets_off] die_after → ride ≠ r_foot ∧ php = 0
safety [hurt_ends] life = l_hurt → hurt_age ≤ HURT
invariant [hurt_clock] life = l_hurt → hurt_age + life_left ≤ HURT
-- Invulnerability ends INVULN_TIME after the hit, mounted or not. This one failed on our real code: _invuln counted
-- down only on foot, so a player hit while riding stayed invulnerable for as long as they rode.
safety [invuln_ends] invuln > 0 → inv_age ≤ INV
invariant [inv_clock] invuln > 0 → invuln + inv_age ≤ INV

termination false

#gen_spec

#check_invariants

set_option veil.violationIsError false in
#model_check interpreted { POISE := 2, ATK := 3, SLAM := 1, HITLEN := 2, DEADT := 2, COOL := 2, BHP := 2, PDMG := 1, PHP := 2, SDMG := 1, HURT := 2, INV := 2, PDEAD := 2, RIDE := 1 } {}

end Boss
