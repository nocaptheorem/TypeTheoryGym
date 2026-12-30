import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace AlgebraicSpecsControlInvariants

-- ============================================================================
-- PART 1: EXACT `Rat` ARITHMETIC, SQUARES, `absQ`, `clampQ` & `grind`
-- Source after drilling: `flight-by-invariant/FlightByInvariant/Core/Scalar.lean`
-- ============================================================================

/-- EXERCISE 1.1: Every rational square is non-negative (`0 ≤ x * x`).
Hint: `by_cases h : 0 ≤ x` and `Rat.mul_nonneg`. -/
@[grind .]
theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · refine Rat.mul_nonneg ?_ ?_
    · assumption
    · assumption
  · have _ : 0 > x := by grind only
    have hn : 0 < -x := by grind only
    have _ : 0 < (-x) * (-x) := by exact (Rat.mul_pos_iff_of_pos_left hn).mpr hn
    grind only

/-- EXERCISE 1.2: A rational square is zero iff its base is zero. -/
theorem sq_eq_zero_iff (x : Rat) : x * x = 0 ↔ x = 0 := by
  constructor <;> intro h <;> grind only

/-- EXERCISE 1.3: The square of any nonzero rational is strictly positive. -/
theorem sq_pos_of_ne_zero {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
 have h : x > 0 ∨ x < 0 := by grind only
 rcases h with h1 | h2
 · exact (Rat.mul_pos_iff_of_pos_left h1).mpr h1
 · suffices h : 0 ≤ x * x by
     by_cases h1: 0 = x * x <;> grind only
   apply sq_nonneg

/-- EXERCISE 1.4: Sum of two rational squares vanishes iff both terms vanish. -/
theorem sum_sq2_eq_zero_iff (x y : Rat) :
  x * x + y * y = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro h
      by_cases h1 : x = 0
      · refine ⟨h1, ?_⟩
        grind only
      · have hx2 : 0 < x * x := sq_pos_of_ne_zero h1
        have hy2 : 0 ≤ y * y := by grind only [sq_nonneg]
        grind only
    · intro ⟨hl, hr⟩
      rw [hl, hr]
      grind only

/-- EXERCISE 1.5: Product of strictly positive rationals is strictly positive. -/
theorem mul_pos_q {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  exact (Rat.mul_pos_iff_of_pos_left ha).mpr hb

/-- EXERCISE 1.6: Quotient of strictly positive rationals is strictly positive. -/
theorem div_pos_q {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  refine (Rat.lt_div_iff' hb).mpr ?_
  · simp only [Rat.mul_zero]
    assumption

theorem div_nonneg_q {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases ha0 : a = 0
  · subst ha0; grind
  · have hp := div_pos_q (show 0 < a by grind) hb
    grind

def absQ (x : Rat) : Rat :=
  if x < 0 then -x else x

/-- EXERCISE 1.7: Rational absolute value is always non-negative. -/
@[grind .]
theorem absQ_nonneg (x : Rat) : 0 ≤ absQ x := by
  unfold absQ
  by_cases h: x < 0 <;> simp [h] <;> grind only

/-- EXERCISE 1.8: `|x| ≤ b ↔ -b ≤ x ∧ x ≤ b`. -/
theorem absQ_le_iff (x b : Rat) : absQ x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold absQ
  grind only

/-- EXERCISE 1.9: Triangle inequality for `absQ`. -/
theorem absQ_add_le (x y : Rat) : absQ (x + y) ≤ absQ x + absQ y := by
  unfold absQ
  grind only

theorem absQ_sq (x : Rat) : absQ x * absQ x = x * x := by
  unfold absQ; split <;> grind

/-- EXERCISE 1.10: If `0 ≤ b` and `x² ≤ b²`, then `|x| ≤ b`.
Hint: Factor `(|x| - b)(|x| + b) = x² - b²`. -/
theorem le_of_sq_le_sq {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  false_or_by_contra
  rename_i hlt
  have hpos : 0 < (a - b) * (a + b) := Rat.mul_pos (by grind) (by grind)
  grind

theorem absQ_le_of_sq_le_sq {x b : Rat} (hb : 0 ≤ b) (h : x * x ≤ b * b) :
    absQ x ≤ b := by
  unfold absQ
  by_cases h1 : x < 0
  · simp only [h1, ↓reduceIte]
    exact le_of_sq_le_sq hb (by grind)
  · simp only [h1, ↓reduceIte]
    exact le_of_sq_le_sq hb h

def clampQ (x lo hi : Rat) : Rat :=
  if x < lo then lo else if hi < x then hi else x

/-- EXERCISE 1.11: Clamping guarantees output within `[lo, hi]` whenever `lo ≤ hi`. -/
theorem clampQ_bounds (x : Rat) {lo hi : Rat} (h : lo ≤ hi) :
  lo ≤ clampQ x lo hi ∧ clampQ x lo hi ≤ hi := by
    unfold clampQ
    constructor
    · by_cases h : x < lo
      · simp only [h, ↓reduceIte, Std.le_refl]
      · simp [h]
        by_cases h2: hi < x
        · simp only [h2, ↓reduceIte]
          have h3 : x ≥ lo := by grind only
          omega
        · simp only [h2, ↓reduceIte]
          have h3: hi ≥ x := by grind only
          grind only
    · by_cases h1 : x < lo
      · simp only [h1, ↓reduceIte]
        assumption
      · simp only [h1, ↓reduceIte]
        by_cases h2: hi < x
        · simp only [h2, ↓reduceIte, Std.le_refl]
        · simp [h2]
          grind only

/-- EXERCISE 1.12: Inside `[lo, hi]`, clamping is the identity; above `hi`, it saturates at `hi`. -/
theorem clampQ_eq_self_and_hi {x lo hi : Rat} (h : lo ≤ hi) :
  (lo ≤ x → x ≤ hi → clampQ x lo hi = x) ∧
  (hi ≤ x → clampQ x lo hi = hi) := by
    constructor
    · intro h1 h2
      unfold clampQ
      grind only
    · intro h1
      unfold clampQ
      grind only

-- ============================================================================
-- PART 2: CERTIFIED FIXED-POINT SPECS, `Fin 4` PHASE TILES & MDP CONTRACTS
-- Source after drilling: `formal/PoseMimicSpec/{RigSpec,PhaseAndMdp}.lean`
-- ============================================================================

inductive BodySide where
  | center | left | right
  deriving DecidableEq, Repr

def BodySide.flip : BodySide → BodySide
  | .center => .center
  | .left   => .right
  | .right  => .left

inductive BoneRole where
  | hips | spine | upperLeg | lowerLeg
  deriving DecidableEq, Repr

structure BoneSpec where
  idx          : Nat
  name         : String
  parentIdx    : Option Nat
  mirrorIdx    : Nat
  role         : BoneRole
  side         : BodySide
  actuatedDofs : Nat
  massMilliKg  : Nat
  upperXDeg    : Int
  lowerXDeg    : Int
  deriving DecidableEq, Repr

/-- A 6-bone mini bipedal rig modeled directly on `PoseMimicSpec/RigSpec.lean`. -/
def miniRig : List BoneSpec := [
  ⟨0, "Hips",       none,   0, .hips,     .center, 0, 8000,  0,   0⟩,
  ⟨1, "Spine",      some 0, 1, .spine,    .center, 3, 2500, 15, -15⟩,
  ⟨2, "RightUpLeg", some 0, 4, .upperLeg, .right,  3, 4500, 65, -80⟩,
  ⟨3, "RightLeg",   some 2, 5, .lowerLeg, .right,  1, 3000, 95,  -2⟩,
  ⟨4, "LeftUpLeg",  some 0, 2, .upperLeg, .left,   3, 4500, 65, -80⟩,
  ⟨5, "LeftLeg",    some 4, 3, .lowerLeg, .left,   1, 3000, 95,  -2⟩
]

def getMiniBone? (i : Nat) : Option BoneSpec := miniRig[i]?

/-- EXERCISE 2.1: Kernel-check that `miniRig` has 6 bones and 11 actuated DOFs. -/
theorem miniRig_count_and_dofs :
    miniRig.length = 6 ∧
    miniRig.foldl (fun acc b => acc + b.actuatedDofs) 0 = 11 := by
  constructor <;> rfl

/-- EXERCISE 2.2: Kernel-check total rig mass equals 25,500 g (25.5 kg). -/
theorem miniRig_total_mass :
  miniRig.foldl (fun acc b => acc + b.massMilliKg) 0 = 25500 := by
    rfl

/-- EXERCISE 2.3: Kernel-check acyclic topological sort: every non-root bone has `parent < idx`. -/
theorem miniRig_acyclic_topo :
  miniRig.all (fun b =>
    match b.parentIdx with
    | none => b.idx == 0
    | some p => p < b.idx) = true := by rfl

/-- EXERCISE 2.4: Kernel-check L/R mirror involution: `mirror(mirror(b)) = b`, flipped side,
same role, same mass, and same joint limits. -/
theorem miniRig_mirror_involution :
    miniRig.all (fun b =>
      match getMiniBone? b.mirrorIdx with
      | none => false
      | some m =>
        m.mirrorIdx == b.idx &&
        m.side == b.side.flip &&
        m.role == b.role &&
        m.massMilliKg == b.massMilliKg &&
        m.upperXDeg == b.upperXDeg &&
        m.lowerXDeg == b.lowerXDeg) = true := by rfl

/-- EXERCISE 2.5: Under Godot's 6DOF sign convention (`anat = [-upperXDeg, -lowerXDeg]`),
prove every `.lowerLeg` (knee) forbids hyperextension (`-lowerXDeg ≤ 2`) and allows ≥ 85° flexion. -/
theorem miniRig_knee_no_hyperext :
    (miniRig.filter (fun b => b.role == .lowerLeg)).all (fun b =>
      (-b.lowerXDeg ≤ 2) && (-b.upperXDeg ≤ -85)) = true := by
  rfl

/-- 4-quadrant phase tile-coding indicator (`PoseMimicSpec/PhaseAndMdp.lean`). -/
def oneHot4 (q i : Fin 4) : Rat :=
  if i = q then 1 else 0

/-- EXERCISE 2.6: Partition of unity — the 4 one-hot phase channels sum to `1`. -/
theorem oneHot4_sum_one (q : Fin 4) :
  oneHot4 q ⟨0, by decide⟩ + oneHot4 q ⟨1, by decide⟩ +
  oneHot4 q ⟨2, by decide⟩ + oneHot4 q ⟨3, by decide⟩ = 1 := by
    match q with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [oneHot4, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Fin.mk_one]
      grind only

/-- EXERCISE 2.7: Pairwise orthogonality of distinct phase channels. -/
theorem oneHot4_orthogonal (q i j : Fin 4) (hne : i ≠ j) :
    oneHot4 q i * oneHot4 q j = 0 := by
  match q with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [Fin.reduceFinMk, Fin.isValue]
      match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
          grind only [oneHot4]

/-- EXERCISE 2.8: Bilinear phase outer product `Φ(q) ⊗ x` preserves squared L2 norm `x²`. -/
theorem bilinear_norm_preserving (q : Fin 4) (x : Rat) :
  let b0 := oneHot4 q ⟨0, by decide⟩ * x
  let b1 := oneHot4 q ⟨1, by decide⟩ * x
  let b2 := oneHot4 q ⟨2, by decide⟩ * x
  let b3 := oneHot4 q ⟨3, by decide⟩ * x
  b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3 = x * x := by
    match q with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
        simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Fin.mk_one]
        grind only [=oneHot4]

/-- EXERCISE 2.9: Concrete counterexample showing why `VecNormalize` destroys one-hot phase
separation in early episodes when Phase 0 has mean `μ₀ = 1` and unvisited Phase 1 has `μ₁ = 0`. -/
theorem vecnorm_destroys_phase_separation :
  let x0 : Int := 1
  let x1 : Int := 0
  let mu0 : Int := 1
  let mu1 : Int := 0
  (x0 > x1) ∧ (x0 - mu0 = x1 - mu1) := by
    constructor <;> omega

inductive StepOutcome where
  | running | physicalFall | timeLimitTruncated
  deriving DecidableEq, Repr

def bellmanTarget (outcome : StepOutcome) (r gamma vNext : Rat) : Rat :=
  match outcome with
  | .physicalFall => r
  | .running => r + gamma * vNext
  | .timeLimitTruncated => r + gamma * vNext

/-- EXERCISE 2.10: Conflating `timeLimitTruncated` with `physicalFall` introduces a strictly
nonzero Bellman bias whenever `γ > 0` and `V(s_next) > 0`. -/
theorem truncation_differs_from_fall (r gamma vNext : Rat)
  (hg : 0 < gamma) (hv : 0 < vNext) :
  bellmanTarget .physicalFall r gamma vNext <
  bellmanTarget .timeLimitTruncated r gamma vNext := by
    dsimp only [bellmanTarget]
    suffices h: gamma * vNext > 0 by
      grind only
    exact mul_pos_q hg hv

structure StepPacket (Obs : Type) where
  nextObs     : Obs
  terminalObs : Option Obs
  done        : Bool
  truncated   : Bool

def validStepPacket {Obs : Type} (p : StepPacket Obs) (obsAfterReset obsTerminal : Obs) : Prop :=
  if p.done then
    p.nextObs = obsAfterReset ∧ p.terminalObs = some obsTerminal
  else
    p.terminalObs = none ∧ p.truncated = false

/-- EXERCISE 2.11: Returning `obsTerminal` directly on `done = true` violates the auto-reset
contract whenever `obsTerminal ≠ obsAfterReset`. -/
theorem legacy_sync_violates_reset_contract {Obs : Type}
    (obsAfterReset obsTerminal : Obs) (_hne : obsTerminal ≠ obsAfterReset) :
    ¬ validStepPacket ⟨obsTerminal, none, true, false⟩ obsAfterReset obsTerminal := by
  grind only [validStepPacket]

-- ============================================================================
-- PART 3: UNREPRESENTABLE STATES — `UnitCircle` (S¹), `Vec3`, `Quat` & `UnitQuat` (S³)
-- Source after drilling: `flight-by-invariant/FlightByInvariant/Core/{Vec3,Orientation}.lean`
-- ============================================================================

@[ext]
structure Vec3 where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq, Repr

namespace Vec3
def zero : Vec3 := ⟨0, 0, 0⟩
@[simp] def add (a b : Vec3) : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
@[simp] def sub (a b : Vec3) : Vec3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
@[simp] def dot (a b : Vec3) : Rat := a.x * b.x + a.y * b.y + a.z * b.z
@[simp] def normSq (a : Vec3) : Rat := a.dot a
instance : Zero Vec3 := ⟨zero⟩
instance : Add Vec3 := ⟨add⟩
instance : Sub Vec3 := ⟨sub⟩
@[simp] theorem zero_x : (0 : Vec3).x = 0 := rfl
@[simp] theorem zero_y : (0 : Vec3).y = 0 := rfl
@[simp] theorem zero_z : (0 : Vec3).z = 0 := rfl
@[simp] theorem sub_x (a b : Vec3) : (a - b).x = a.x - b.x := rfl
@[simp] theorem sub_y (a b : Vec3) : (a - b).y = a.y - b.y := rfl
@[simp] theorem sub_z (a b : Vec3) : (a - b).z = a.z - b.z := rfl

theorem normSq_eq_zero_iff (v : Vec3) : v.normSq = 0 ↔ v = 0 := by
  constructor
  · intro h
    simp only [normSq, dot] at h
    have hx := sq_nonneg v.x
    have hy := sq_nonneg v.y
    have hz := sq_nonneg v.z
    have hx0 : v.x * v.x = 0 := by grind
    have hy0 : v.y * v.y = 0 := by grind
    have hz0 : v.z * v.z = 0 := by grind
    ext
    · exact (sq_eq_zero_iff v.x).mp hx0
    · exact (sq_eq_zero_iff v.y).mp hy0
    · exact (sq_eq_zero_iff v.z).mp hz0
  · intro h; subst h; simp;
end Vec3

/-- Trig-free exact planar angle `(c, s) = (cos θ, sin θ)` on `S¹`. -/
@[ext]
structure UnitCircle where
  c    : Rat
  s    : Rat
  unit : c * c + s * s = 1
  deriving DecidableEq, Repr

namespace UnitCircle
def zero : UnitCircle := ⟨1, 0, by grind⟩
def pos90 : UnitCircle := ⟨0, 1, by grind⟩
def add (a b : UnitCircle) : UnitCircle :=
  ⟨a.c * b.c - a.s * b.s, a.s * b.c + a.c * b.s, by have := a.unit; have := b.unit; grind⟩
def neg (a : UnitCircle) : UnitCircle :=
  ⟨a.c, -a.s, by have := a.unit; grind⟩
end UnitCircle

/-- EXERCISE 3.1: Every point on `S¹` has `c² ≤ 1`. -/
theorem unitCircle_cos_sq_le_one (a : UnitCircle) : a.c * a.c ≤ 1 := by
  nlinarith [a.unit]

/-- EXERCISE 3.2: Any nonzero tilt (`sin θ ≠ 0`) strictly reduces cosine (`cos θ < 1`). -/
theorem unitCircle_cos_lt_one_of_sin_ne_zero (tilt : UnitCircle) (hs : tilt.s ≠ 0) :
    tilt.c < 1 := by
  rcases tilt with ⟨c, s, h⟩
  dsimp only at hs
  dsimp only
  have hpos : 0 < s * s := mul_self_pos.mpr hs
  nlinarith

/-- EXERCISE 3.3: Adding an angle and its negation on `S¹` returns `UnitCircle.zero`. -/
theorem unitCircle_add_neg_eq_zero (a : UnitCircle) :
    a.add a.neg = UnitCircle.zero := by
  sorry

def tiltedThrustHorizontal (F : Rat) (tilt : UnitCircle) : Rat := F * tilt.s
def tiltedThrustVertical   (F : Rat) (tilt : UnitCircle) : Rat := F * tilt.c

/-- EXERCISE 3.4: Total thrust magnitude squared is conserved across horizontal and vertical components. -/
theorem tiltedThrust_magnitude_conserved (F : Rat) (tilt : UnitCircle) :
    let fx := tiltedThrustHorizontal F tilt
    let fy := tiltedThrustVertical F tilt
    fx * fx + fy * fy = F * F := by
  sorry

/-- EXERCISE 3.5: Scaling thrust by `(mass * g) / cos θ` maintains exact vertical hover while
producing clean lateral drive `(mass * g) * (sin θ / cos θ)`. -/
theorem tiltCompensated_hover_and_lateral
    (mass g : Rat) (tilt : UnitCircle) (hUpright : 0 < tilt.c) :
    let cmd := (mass * g) / tilt.c
    tiltedThrustVertical cmd tilt - mass * g = 0 ∧
    tiltedThrustHorizontal cmd tilt = (mass * g) * (tilt.s / tilt.c) := by
  sorry

@[ext]
structure Quat where
  x : Rat
  y : Rat
  z : Rat
  w : Rat
  deriving DecidableEq, Repr

namespace Quat
def identity : Quat := ⟨0, 0, 0, 1⟩
def zero : Quat := ⟨0, 0, 0, 0⟩
@[simp] def ofVec3 (v : Vec3) : Quat := ⟨v.x, v.y, v.z, 0⟩
@[simp] def imag (q : Quat) : Vec3 := ⟨q.x, q.y, q.z⟩
@[simp] def neg (q : Quat) : Quat := ⟨-q.x, -q.y, -q.z, -q.w⟩
@[simp] def scale (s : Rat) (q : Quat) : Quat := ⟨s * q.x, s * q.y, s * q.z, s * q.w⟩
@[simp] def conj (q : Quat) : Quat := ⟨-q.x, -q.y, -q.z, q.w⟩
@[simp] def mul (p q : Quat) : Quat :=
  ⟨p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y,
   p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x,
   p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w,
   p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z⟩
instance : Neg Quat := ⟨neg⟩
instance : Mul Quat := ⟨mul⟩
@[simp] theorem neg_def (q : Quat) : -q = q.neg := rfl
@[simp] theorem mul_def (p q : Quat) : p * q = p.mul q := rfl
@[simp] def dot4 (p q : Quat) : Rat := p.x * q.x + p.y * q.y + p.z * q.z + p.w * q.w
@[simp] def normSq (q : Quat) : Rat := q.dot4 q
@[simp] def kinematicsDeriv (q : Quat) (ω : Vec3) : Quat := scale (1 / 2) (q * ofVec3 ω)
def rotateVec (q : Quat) (v : Vec3) : Vec3 := ((q * ofVec3 v) * q.conj).imag
def canonicalHemisphere (q : Quat) : Quat := if q.w < 0 then -q else q
end Quat

/-- EXERCISE 3.6: Euler's Four-Square Multiplicative Norm Identity `‖p ⊗ q‖² = ‖p‖² · ‖q‖²`. -/
theorem quat_normSq_mul (p q : Quat) : (p * q).normSq = p.normSq * q.normSq := by
  sorry

/-- EXERCISE 3.7: Quaternion conjugation is an anti-homomorphism: `(p ⊗ q)* = q* ⊗ p*`. -/
theorem quat_conj_mul (p q : Quat) : (p * q).conj = q.conj * p.conj := by
  sorry

/-- EXERCISE 3.8: Tangent-space norm invariance: `⟨q, q̇⟩ = 0` for all `q` and body rate `ω`. -/
theorem quat_kinematics_tangent_orthogonality (q : Quat) (ω : Vec3) :
    q.dot4 (Quat.kinematicsDeriv q ω) = 0 := by
  sorry

/-- Dependent subtype `UnitQuat` (`S³`): makes non-unit orientations unrepresentable! -/
@[ext]
structure UnitQuat where
  val  : Quat
  unit : val.normSq = 1
  deriving DecidableEq, Repr

namespace UnitQuat
def identity : UnitQuat := ⟨Quat.identity, by simp [Quat.identity];⟩
def mul (p q : UnitQuat) : UnitQuat :=
  ⟨p.val * q.val, by rw [quat_normSq_mul, p.unit, q.unit]; grind⟩
def inv (q : UnitQuat) : UnitQuat :=
  ⟨q.val.conj, by have h := q.unit; simp at h ⊢; grind⟩
instance : Mul UnitQuat := ⟨mul⟩
@[simp] theorem mul_val (p q : UnitQuat) : (p * q).val = p.val * q.val := rfl
end UnitQuat

/-- EXERCISE 3.9: On `S³`, conjugation is the exact left group inverse: `q.inv * q = identity`. -/
theorem unitQuat_inv_mul_self (q : UnitQuat) : q.inv * q = UnitQuat.identity := by
  sorry

/-- EXERCISE 3.10: Global rank-3 isometry on `S³`: `‖q̇‖² = ¼ ‖ω‖²` everywhere (zero gimbal lock!). -/
theorem unitQuat_kinematics_isometry (q : UnitQuat) (ω : Vec3) :
    (Quat.kinematicsDeriv q.val ω).normSq = (1 / 4) * ω.normSq := by
  sorry

/-- EXERCISE 3.11: Hemisphere canonicalization enforces `w ≥ 0`, and antipodal negation `-q`
induces the exact same 3D rotation `rotateVec (-q) v = rotateVec q v`. -/
theorem quat_canonical_and_double_cover (q : Quat) (v : Vec3) :
    0 ≤ (Quat.canonicalHemisphere q).w ∧
    Quat.rotateVec (-q) v = Quat.rotateVec q v := by
  sorry

/-- EXERCISE 3.12: Global injectivity of 4D quaternion kinematics on `S³`: `q̇₁ = q̇₂ ↔ ω₁ = ω₂`.
Hint: Show `kinematicsDeriv q (ω₁ - ω₂) = 0`, apply `unitQuat_kinematics_isometry`, then `Vec3.normSq_eq_zero_iff`. -/
theorem unitQuat_kinematics_injective (q : UnitQuat) (ω1 ω2 : Vec3) :
    Quat.kinematicsDeriv q.val ω1 = Quat.kinematicsDeriv q.val ω2 ↔ ω1 = ω2 := by
  sorry

-- ============================================================================
-- PART 4: PARAMETRIC ALGEBRAIC SPECS — `OrderedField`, `RigidGroup` & `DecayKernel`
-- Source after drilling: `formal/PoseMimicSpec/{OrderedField,So3Quat,RewardAndConservation}.lean`
-- ============================================================================

class HasZero (K : Type) where
  zero : K

class HasOne (K : Type) where
  one : K

instance {K : Type} [HasZero K] : OfNat K 0 where ofNat := HasZero.zero
instance {K : Type} [HasOne K]  : OfNat K 1 where ofNat := HasOne.one

class OrderedField (K : Type) extends
    Add K, Sub K, Mul K, Div K, Neg K, LE K, LT K, HasZero K, HasOne K where
  add_assoc       : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm        : ∀ a b : K, a + b = b + a
  zero_add        : ∀ a : K, (0 : K) + a = a
  add_neg_cancel  : ∀ a : K, a + (-a) = 0
  sub_eq_add_neg  : ∀ a b : K, a - b = a + (-b)
  mul_assoc       : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm        : ∀ a b : K, a * b = b * a
  one_mul         : ∀ a : K, (1 : K) * a = a
  left_distrib    : ∀ a b c : K, a * (b + c) = a * b + a * c
  inv             : K → K
  div_eq_mul_inv  : ∀ a b : K, a / b = a * inv b
  mul_inv_cancel  : ∀ a : K, a ≠ 0 → a * inv a = 1
  zero_lt_one     : (0 : K) < 1
  le_refl         : ∀ a : K, a ≤ a
  le_trans        : ∀ {a b c : K}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm     : ∀ {a b : K}, a ≤ b → b ≤ a → a = b
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ (a ≤ b ∧ ¬ b ≤ a)
  le_total        : ∀ a b : K, a ≤ b ∨ b ≤ a
  add_le_add_left : ∀ {a b : K}, a ≤ b → ∀ c : K, c + a ≤ c + b
  mul_nonneg      : ∀ {a b : K}, (0 : K) ≤ a → (0 : K) ≤ b → (0 : K) ≤ a * b
  mul_pos         : ∀ {a b : K}, (0 : K) < a → (0 : K) < b → (0 : K) < a * b

namespace OF
variable {K : Type} [OrderedField K]

theorem add_zero (a : K) : a + 0 = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem mul_one (a : K) : a * 1 = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem neg_add_cancel (a : K) : (-a) + a = 0 := by
  rw [OrderedField.add_comm, OrderedField.add_neg_cancel]

/-- EXERCISE 4.1: Left additive cancellation in any `OrderedField K`. -/
theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  sorry

/-- EXERCISE 4.2: Uniqueness of additive inverse (`a + b = 0 → -a = b`). -/
theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  sorry

theorem neg_neg (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

/-- EXERCISE 4.3: Multiplication by zero (`a * 0 = 0`) from field axioms alone. -/
theorem mul_zero (a : K) : a * 0 = 0 := by
  sorry

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← OrderedField.left_distrib, OrderedField.add_neg_cancel, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [OrderedField.mul_comm, mul_neg, OrderedField.mul_comm]

/-- EXERCISE 4.4: Product of two negations (`(-a) * (-b) = a * b`). -/
theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  sorry

theorem add_le_add_right {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left h c

theorem neg_nonneg_of_nonpos {a : K} (ha : a ≤ 0) : (0 : K) ≤ -a := by
  have h := add_le_add_right ha (-a)
  rw [OrderedField.add_neg_cancel, OrderedField.zero_add] at h
  exact h

/-- EXERCISE 4.5: Every square is non-negative in any `OrderedField K` (without `grind`!). -/
theorem sq_nonneg (a : K) : (0 : K) ≤ a * a := by
  sorry

theorem lt_imp_le {a b : K} (h : a < b) : a ≤ b :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_gt {a b : K} (h : b < a) : ¬ a ≤ b :=
  ((OrderedField.lt_iff_le_not_le b a).mp h).2

theorem ne_of_gt {a b : K} (h : b < a) : a ≠ b := by
  intro heq; subst heq
  exact ((OrderedField.lt_iff_le_not_le a a).mp h).2 (OrderedField.le_refl a)

theorem add_lt_add_right {a b : K} (h : a < b) (c : K) : a + c < b + c := by
  rw [OrderedField.lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_right h.1 c, ?_⟩
  intro hle
  have h1 := add_le_add_right hle (-c)
  rw [OrderedField.add_assoc, OrderedField.add_assoc,
      OrderedField.add_neg_cancel, add_zero, add_zero] at h1
  exact h.2 h1

theorem neg_neg_of_pos {a : K} (ha : (0 : K) < a) : -a < 0 := by
  have h := add_lt_add_right ha (-a)
  rw [OrderedField.add_neg_cancel, OrderedField.zero_add] at h
  exact h

theorem neg_pos_of_neg {a : K} (ha : a < 0) : (0 : K) < -a := by
  have h := add_lt_add_right ha (-a)
  rw [OrderedField.add_neg_cancel, OrderedField.zero_add] at h
  exact h

/-- EXERCISE 4.6: The multiplicative inverse of any positive element is positive. -/
theorem inv_pos {a : K} (ha : (0 : K) < a) : (0 : K) < OrderedField.inv a := by
  sorry

theorem sq_pos_of_ne_zero {a : K} (ha : a ≠ 0) : (0 : K) < a * a := by
  cases OrderedField.le_total (0 : K) a with
  | inl h =>
    have hpos : (0 : K) < a := (OrderedField.lt_iff_le_not_le 0 a).mpr
      ⟨h, fun hle => ha (OrderedField.le_antisymm hle h)⟩
    exact OrderedField.mul_pos hpos hpos
  | inr h =>
    have hneg : a < 0 := (OrderedField.lt_iff_le_not_le a 0).mpr
      ⟨h, fun hle => ha (OrderedField.le_antisymm h hle)⟩
    have hsq := OrderedField.mul_pos (neg_pos_of_neg hneg) (neg_pos_of_neg hneg)
    rw [neg_mul_neg] at hsq
    exact hsq

end OF

/-- Abstract `SE(3)` rigid transform group (`PoseMimicSpec/So3Quat.lean`). -/
class RigidGroup (G : Type) where
  id         : G
  comp       : G → G → G
  inv        : G → G
  comp_assoc : ∀ a b c : G, comp (comp a b) c = comp a (comp b c)
  comp_id    : ∀ a : G, comp a id = a
  id_comp    : ∀ a : G, comp id a = a
  comp_inv   : ∀ a : G, comp a (inv a) = id
  inv_comp   : ∀ a : G, comp (inv a) a = id

/-- EXERCISE 4.7: Stripping `BodyOffset` recovers the true bone transform identically. -/
theorem rigid_body_offset_strip_roundtrip {G : Type} [RigidGroup G] (T_bone O_body : G) :
    RigidGroup.comp (RigidGroup.comp T_bone O_body) (RigidGroup.inv O_body) = T_bone := by
  sorry

/-- EXERCISE 4.8: Inverse of a composition reverses order: `(a ∘ b)⁻¹ = b⁻¹ ∘ a⁻¹`. -/
theorem rigid_inv_comp_distrib {G : Type} [RigidGroup G] (a b : G) :
    RigidGroup.inv (RigidGroup.comp a b) =
      RigidGroup.comp (RigidGroup.inv b) (RigidGroup.inv a) := by
  sorry

/-- EXERCISE 4.9: Global yaw-frame invariance of root-local bone observations:
`(R_yaw ∘ R_root)⁻¹ ∘ (R_yaw ∘ T_bone) = R_root⁻¹ ∘ T_bone`. -/
theorem rigid_global_yaw_invariance {G : Type} [RigidGroup G] (R_yaw R_root T_bone : G) :
    RigidGroup.comp (RigidGroup.inv (RigidGroup.comp R_yaw R_root))
      (RigidGroup.comp R_yaw T_bone) =
    RigidGroup.comp (RigidGroup.inv R_root) T_bone := by
  sorry

/-- EXERCISE 4.10: Newton's 3rd Law — ghost external torque vanishes for all `τ` iff `reactionScale = 1`. -/
theorem newton_third_law_iff_unit_reaction {K : Type} [OrderedField K] (reactionScale : K) :
    (∀ τ : K, τ + (-(reactionScale * τ)) = 0) ↔ reactionScale = 1 := by
  sorry

def netExternalTorque {K : Type} [OrderedField K] (torques : List (K × K)) : K :=
  torques.foldl (fun acc p => acc + (p.1 + p.2)) 0

/-- EXERCISE 4.11: Equal-and-opposite joint torque pairs sum to zero across any skeleton tree. -/
theorem net_external_torque_zero_of_balanced {K : Type} [OrderedField K]
    (jointTorques : List K) :
    netExternalTorque (jointTorques.map (fun τ => (τ, -τ))) = 0 := by
  sorry

structure DecayKernel (K : Type) [OrderedField K] where
  eval        : K → K
  eval_zero   : eval 0 = 1
  eval_pos    : ∀ x : K, (0 : K) < eval x
  eval_le_one : ∀ x : K, (0 : K) ≤ x → eval x ≤ 1
  eval_lt_one : ∀ x : K, (0 : K) < x → eval x < 1
  strict_anti : ∀ {x y : K}, x < y → eval y < eval x

/-- EXERCISE 4.12: Anti-self-sabotage — if the controller tracks `qRef + δ` (`δ ≠ 0`) while
the reward scores `(q - qRef)²`, even perfect tracking gets reward strictly `< 1`. -/
theorem controller_reward_mismatch_penalizes_zero_action {K : Type} [OrderedField K]
    (kPose : DecayKernel K) (qRef δ : K) (hδ : δ ≠ 0) :
    let qActual := qRef + δ
    let errSq := (qActual - qRef) * (qActual - qRef)
    kPose.eval errSq < 1 := by
  sorry

-- ============================================================================
-- PART 5: OPEN-LOOP FRAGILITY & CLOSED-LOOP FEEDBACK TOPOLOGY
-- Source after drilling: `flight-by-invariant/FlightByInvariant/Act0` & `Act1`
-- ============================================================================

@[ext]
structure Kinematic1D where
  pos : Rat
  vel : Rat
  deriving DecidableEq, Repr

def stepConstForce1D (s : Kinematic1D) (mass netForce dt : Rat) : Kinematic1D :=
  let a := netForce / mass
  ⟨s.pos + s.vel * dt + (1 / 2) * a * dt * dt, s.vel + a * dt⟩

structure OpenLoopSchedule where
  launchThrust : Rat
  brakeThrust  : Rat
  hoverThrust  : Rat
  phaseDur     : Rat
  deriving DecidableEq, Repr

def computeSchedule (z0 targetZ mass g T : Rat) : OpenLoopSchedule :=
  let aPlan := (targetZ - z0) / (T * T)
  { launchThrust := mass * g + mass * aPlan
    brakeThrust  := mass * g - mass * aPlan
    hoverThrust  := mass * g
    phaseDur     := T }

def runOpenLoopSchedule (sched : OpenLoopSchedule) (z0 actualMass g extForce hoverTime : Rat) :
    Kinematic1D :=
  let s1 := stepConstForce1D ⟨z0, 0⟩ actualMass (sched.launchThrust - actualMass * g + extForce) sched.phaseDur
  let s2 := stepConstForce1D s1 actualMass (sched.brakeThrust - actualMass * g + extForce) sched.phaseDur
  stepConstForce1D s2 actualMass (sched.hoverThrust - actualMass * g + extForce) hoverTime

/-- EXERCISE 5.1: In a sterile vacuum (`actualMass = mass`, `extForce = 0`), the precomputed
open-loop schedule reaches `⟨targetZ, 0⟩` and parks there for every `hoverTime`. -/
theorem openLoop_nominal_sterile_success
    (z0 targetZ mass g T hoverTime : Rat) (hm : 0 < mass) (hT : 0 < T) :
    runOpenLoopSchedule (computeSchedule z0 targetZ mass g T) z0 mass g 0 hoverTime =
      ⟨targetZ, 0⟩ := by
  sorry

/-- EXERCISE 5.2: Any nonzero initial tilt (`tilt.s ≠ 0`) under blind hover thrust produces
simultaneous nonzero lateral acceleration (`g * sin θ ≠ 0`) and negative vertical acceleration (`g * (cos θ - 1) < 0`). -/
theorem exhibitB_small_tilt_crashes_and_drifts
    (g : Rat) (tilt : UnitCircle) (hg : 0 < g) (hTilt : tilt.s ≠ 0) :
    g * tilt.s ≠ 0 ∧ g * (tilt.c - 1) < 0 := by
  sorry

/-- EXERCISE 5.3: Deploying an empty payload anchor (`anchorMass > 0`) at off-axis `hookOffsetX ≠ 0`
creates strictly negative net lift and nonzero pitching torque. -/
theorem exhibitC_empty_anchor_forces
    (droneMass anchorMass g hookOffsetX : Rat)
    (ha : 0 < anchorMass) (hg : 0 < g) (hOff : hookOffsetX ≠ 0) :
    droneMass * g - (droneMass + anchorMass) * g < 0 ∧
    hookOffsetX * (-anchorMass * g) ≠ 0 := by
  sorry

def rolloutOpenLoop (u : Nat → Rat) (mass dt disturbance : Rat) : Nat → Kinematic1D
  | 0 => ⟨0, 0⟩
  | k + 1 =>
    let prev := rolloutOpenLoop u mass dt disturbance k
    ⟨prev.pos + dt * prev.vel, prev.vel + dt * ((u k + disturbance) / mass)⟩

/-- EXERCISE 5.4: Exact perturbation superposition: after `k` ticks, constant disturbance `δ`
shifts open-loop velocity by `k * dt * (δ / mass)`. -/
theorem rolloutOpenLoop_vel_divergence
    (u : Nat → Rat) (mass dt delta : Rat) (hm : mass ≠ 0) :
    ∀ k : Nat,
      (rolloutOpenLoop u mass dt delta k).vel -
        (rolloutOpenLoop u mass dt 0 k).vel =
      (k : Rat) * dt * (delta / mass) := by
  sorry

/-- EXERCISE 5.5: Universal Open-Loop Impossibility — no state-independent schedule `u : Nat → Rat`
can bring the drone to rest at tick `N ≥ 1` under both `δ = 0` and any `δ ≠ 0`. -/
theorem openLoop_cannot_reject_disturbance
    (u : Nat → Rat) (mass dt delta : Rat) (N : Nat)
    (hm : 0 < mass) (hdt : 0 < dt) (hN : 1 ≤ N) (hDelta : delta ≠ 0)
    (hNom : (rolloutOpenLoop u mass dt 0 N).vel = 0) :
    (rolloutOpenLoop u mass dt delta N).vel ≠ 0 := by
  sorry

structure ClosedLoopSystem (State Obs Act Dist : Type) where
  observe    : State → Obs
  controller : Obs → Act
  plant      : State → Act → Dist → State

def ClosedLoopSystem.step {S O A D : Type} (sys : ClosedLoopSystem S O A D) (d : D) (s : S) : S :=
  sys.plant s (sys.controller (sys.observe s)) d

def ClosedLoopSystem.run {S O A D : Type} (sys : ClosedLoopSystem S O A D) (s0 : S) : List D → S
  | []      => s0
  | d :: ds => sys.run (sys.step d s0) ds

structure TransportState where
  senderAssumedDelivered : Nat
  peerActualReceived     : Nat
  deriving DecidableEq, Repr

def stepOpenLoopTransport (target : Nat) (netDelivered : Bool) (s : TransportState) : TransportState :=
  if s.senderAssumedDelivered < target then
    { senderAssumedDelivered := s.senderAssumedDelivered + 1
      peerActualReceived     := if netDelivered then s.peerActualReceived + 1 else s.peerActualReceived }
  else s

def closedLoopAckTransport (target : Nat) : ClosedLoopSystem TransportState Nat Bool Bool where
  observe    := fun s => s.peerActualReceived
  controller := fun acked => decide (acked < target)
  plant      := fun s sendCmd netDelivered =>
    let newPeer := if sendCmd && netDelivered then s.peerActualReceived + 1 else s.peerActualReceived
    { senderAssumedDelivered := newPeer, peerActualReceived := newPeer }

/-- EXERCISE 5.6: A single dropped packet desyncs the open-loop transport sender immediately. -/
theorem openLoopTransport_desyncs_on_single_drop (target : Nat) (hTarget : 0 < target) :
    let s1 := stepOpenLoopTransport target false ⟨0, 0⟩
    s1.senderAssumedDelivered ≠ s1.peerActualReceived := by
  sorry

/-- EXERCISE 5.7: Single-step invariant of `closedLoopAckTransport` (sync + bound + progress).
(Note: Keep an eye on `closedLoopAckTransport.plant` — you will AUDIT this in Part 10!) -/
theorem closedLoopAck_step_invariant (target : Nat) (net : Bool) (s : TransportState)
    (_hSync : s.senderAssumedDelivered = s.peerActualReceived)
    (hBound : s.peerActualReceived ≤ target) :
    let s' := (closedLoopAckTransport target).step net s
    s'.senderAssumedDelivered = s'.peerActualReceived ∧
    s'.peerActualReceived ≤ target ∧
    (s.peerActualReceived < target → net = true → s'.peerActualReceived = s.peerActualReceived + 1) := by
  sorry

/-- EXERCISE 5.8: Multi-step trace preservation of `closedLoopAckTransport` over any `netTrace : List Bool`.
Hint: `induction netTrace generalizing s`. -/
theorem closedLoopAck_run_preserves_sync (target : Nat) (netTrace : List Bool) (s : TransportState)
    (hSync : s.senderAssumedDelivered = s.peerActualReceived)
    (hBound : s.peerActualReceived ≤ target) :
    let s' := (closedLoopAckTransport target).run s netTrace
    s'.senderAssumedDelivered = s'.peerActualReceived ∧
    s'.peerActualReceived ≤ target := by
  sorry

def pdThrust (kp kd targetZ z v : Rat) : Rat :=
  kp * (targetZ - z) - kd * v

/-- EXERCISE 5.9: With `kd = 0`, proportional control is algebraically identical to Hooke's spring law. -/
theorem pController_eq_hookes_law (kp targetZ z v : Rat) :
    pdThrust kp 0 targetZ z v = -kp * (z - targetZ) := by
  sorry

/-- EXERCISE 5.10: At rest (`v = 0`), velocity damping vanishes identically. -/
theorem damping_vanishes_at_rest (kp kd targetZ z : Rat) :
    pdThrust kp kd targetZ z 0 = kp * (targetZ - z) := by
  sorry

-- ============================================================================
-- PART 6: CONTINUOUS & DISCRETE LYAPUNOV ENERGY — EULER vs MIDPOINT vs STABLE-PD
-- Source after drilling: `FlightByInvariant/Act1` + `PoseMimicSpec/DiscreteStablePd.lean`
-- ============================================================================

def kineticEnergy (mass v : Rat) : Rat := (1 / 2) * mass * v * v
def potentialEnergy (kp targetZ z : Rat) : Rat := (1 / 2) * kp * (z - targetZ) * (z - targetZ)
def energyLedger (mass kp targetZ : Rat) (s : Kinematic1D) : Rat :=
  kineticEnergy mass s.vel + potentialEnergy kp targetZ s.pos

def energyLieDeriv (mass kp targetZ : Rat) (s : Kinematic1D) (netForce : Rat) : Rat :=
  kp * (s.pos - targetZ) * s.vel + mass * s.vel * (netForce / mass)

/-- EXERCISE 6.1: For `mass > 0` and `kp > 0`, the Energy Ledger is always non-negative. -/
theorem energyLedger_nonneg {mass kp : Rat} (targetZ : Rat) (s : Kinematic1D)
    (hm : 0 < mass) (hkp : 0 < kp) :
    0 ≤ energyLedger mass kp targetZ s := by
  sorry

/-- EXERCISE 6.2: Positive-definiteness — `energyLedger = 0` iff parked motionless at `targetZ`. -/
theorem energyLedger_eq_zero_iff {mass kp : Rat} (targetZ : Rat) (s : Kinematic1D)
    (hm : 0 < mass) (hkp : 0 < kp) :
    energyLedger mass kp targetZ s = 0 ↔ s.pos = targetZ ∧ s.vel = 0 := by
  sorry

/-- EXERCISE 6.3: Pure P-control (`kd = 0`) conserves energy (`dE/dt = 0`) — energy is trapped! -/
theorem pController_energy_conserved
    (mass kp targetZ : Rat) (s : Kinematic1D) (hm : 0 < mass) :
    energyLieDeriv mass kp targetZ s (pdThrust kp 0 targetZ s.pos s.vel) = 0 := by
  sorry

/-- EXERCISE 6.4: 90° phase sloshing — along any level set `E = E0 > 0`, turnaround (`v = 0`)
forces `pos ≠ targetZ`, and target crossing (`pos = targetZ`) forces `vel ≠ 0`. -/
theorem energyLedger_phase_exchange
    {mass kp targetZ E0 : Rat} (s : Kinematic1D)
    (_hm : 0 < mass) (_hkp : 0 < kp) (hE0 : 0 < E0)
    (hLevel : energyLedger mass kp targetZ s = E0) :
    (s.vel = 0 → kineticEnergy mass s.vel = 0 ∧ potentialEnergy kp targetZ s.pos = E0 ∧ s.pos ≠ targetZ) ∧
    (s.pos = targetZ → potentialEnergy kp targetZ s.pos = 0 ∧ kineticEnergy mass s.vel = E0 ∧ s.vel ≠ 0) := by
  sorry

/-- EXERCISE 6.5: Velocity damping (`kd > 0`) opens an energy exit: `dE/dt = -kd * v² ≤ 0`,
strictly negative whenever `v ≠ 0`. -/
theorem pdController_drains_energy
    (mass kp kd targetZ : Rat) (s : Kinematic1D) (hm : 0 < mass) (hkd : 0 < kd) :
    let dEdt := energyLieDeriv mass kp targetZ s (pdThrust kp kd targetZ s.pos s.vel)
    dEdt = -kd * (s.vel * s.vel) ∧ dEdt ≤ 0 ∧ (s.vel ≠ 0 → dEdt < 0) := by
  sorry

/-- EXERCISE 6.6: Implicit Midpoint Discrete Energy Balance — for ANY discrete step satisfying
implicit midpoint dynamics, `E(s') - E(s) = -dt * kd * vMid²` exactly! -/
theorem midpoint_step_energy_balance
    (mass kp kd targetZ dt : Rat) (s s' : Kinematic1D)
    (hPos : s'.pos - s.pos = dt * ((s.vel + s'.vel) / 2))
    (hVel : mass * (s'.vel - s.vel) =
      dt * (kp * (targetZ - (s.pos + s'.pos) / 2) - kd * ((s.vel + s'.vel) / 2))) :
    let vMid := (s.vel + s'.vel) / 2
    energyLedger mass kp targetZ s' - energyLedger mass kp targetZ s =
      -dt * kd * (vMid * vMid) := by
  sorry

/-- Explicit (Forward) Euler step for undamped spring `z' = z + dt*v`, `v' = v - dt*(kp/m)*z`. -/
def explicitEulerSpring (mass kp dt : Rat) (s : Kinematic1D) : Kinematic1D :=
  ⟨s.pos + dt * s.vel, s.vel - dt * (kp / mass) * s.pos⟩

/-- EXERCISE 6.7: **The Discrete Instability Reveal** (connecting `FlightByInvariant` to `PoseMimicSpec`):
Even though continuous P-control conserves energy (`dE/dt = 0`), Explicit Euler **strictly injects
phantom energy** at every tick: `E(s') = (1 + dt² * kp / mass) * E(s)`! -/
theorem explicitEuler_spring_injects_energy
    (mass kp dt : Rat) (s : Kinematic1D)
    (hm : 0 < mass) (hkp : 0 < kp) (hdt : 0 < dt)
    (hEpos : 0 < energyLedger mass kp 0 s) :
    let s' := explicitEulerSpring mass kp dt s
    energyLedger mass kp 0 s' = (1 + (dt * dt * kp) / mass) * energyLedger mass kp 0 s ∧
    energyLedger mass kp 0 s < energyLedger mass kp 0 s' := by
  sorry

/-- 1-DOF joint state `(θ, y)` where `y = h * ω` (`PoseMimicSpec/DiscreteStablePd.lean`). -/
@[ext]
structure JointState where
  theta : Rat
  y     : Rat
  deriving DecidableEq, Repr

def mechEnergy (α : Rat) (s : JointState) : Rat :=
  (α * (s.theta * s.theta) + s.y * s.y) / 2

def stablePdStep (α β : Rat) (s : JointState) : JointState :=
  let denom := 1 + β + α
  let yNext := (-(α * s.theta) + s.y) / denom
  ⟨s.theta + yNext, yNext⟩

/-- EXERCISE 6.8: Backward-Euler equivalence of Tan et al. (2011) Stable-PD:
`y' - y = -α θ' - β y'`. -/
theorem stablePd_backward_euler_identity
    (α β : Rat) (hα : 0 < α) (hβ : 0 ≤ β) (s : JointState) :
    let s' := stablePdStep α β s
    s'.y - s.y = -(α * s'.theta) - β * s'.y := by
  sorry

/-- EXERCISE 6.9: Telescoping algebraic identity `2 * b * (b - a) = (b² - a²) + (b - a)²`. -/
theorem two_mul_diff_identity (a b : Rat) :
    2 * (b * (b - a)) = (b * b - a * a) + (b - a) * (b - a) := by
  sorry

/-- EXERCISE 6.10: **Unconditional Discrete Lyapunov Passivity of Stable-PD**:
For ALL `α > 0`, `β ≥ 0`, and ANY state `s`, `mechEnergy α (stablePdStep α β s) ≤ mechEnergy α s`! -/
theorem stablePd_lyapunov_passivity
    (α β : Rat) (hα : 0 < α) (hβ : 0 ≤ β) (s : JointState) :
    mechEnergy α (stablePdStep α β s) ≤ mechEnergy α s := by
  sorry

/-- EXERCISE 6.11: Bandwidth-capped rest-step velocity bound for Stable-PD (`y = 0, θ ≥ 0`). -/
theorem stablePd_rest_step_velocity_bound
    (α αMax β θ : Rat)
    (hα : 0 < α) (hαLe : α ≤ αMax) (hβ : 0 ≤ β) (hθ : 0 ≤ θ) :
    let s' := stablePdStep α β ⟨θ, 0⟩
    (-(αMax * θ)) ≤ s'.y ∧ s'.y ≤ 0 := by
  sorry

/-- EXERCISE 6.12: **Pure-PD Steady-State Gravity Sag (`Δz = mg / kp`)**:
Under downward gravity `-mg` with no feedforward, the unique resting equilibrium is strictly
below `targetZ` at `targetZ - (mass * g) / kp`. -/
theorem purePD_unique_sag_equilibrium
    (mass g kp kd targetZ : Rat) (s : Kinematic1D)
    (hm : 0 < mass) (hg : 0 < g) (hkp : 0 < kp) :
    let zSag := targetZ - (mass * g) / kp
    (s.vel = 0 ∧ pdThrust kp kd targetZ s.pos s.vel - mass * g = 0) ↔
    (s.pos = zSag ∧ s.vel = 0 ∧ zSag < targetZ) := by
  sorry

-- ============================================================================
-- PART 7: PID WINDUP, NECESSARY OVERSHOOT & 3-STRATA DIVISION OF LABOR
-- Source after drilling: `flight-by-invariant/FlightByInvariant/Act2/PatchVsPhysics.lean`
-- ============================================================================

@[ext]
structure PIDState1D where
  pos   : Rat
  vel   : Rat
  integ : Rat
  deriving DecidableEq, Repr

def pidThrust (kp kd ki targetZ : Rat) (s : PIDState1D) : Rat :=
  pdThrust kp kd targetZ s.pos s.vel + ki * s.integ

def pidDeriv (mass g kp kd ki targetZ : Rat) (s : PIDState1D) : PIDState1D :=
  { pos := s.vel, vel := (pidThrust kp kd ki targetZ s - mass * g) / mass, integ := targetZ - s.pos }

/-- EXERCISE 7.1: Adding the integral accumulator restores the unique resting equilibrium to
`pos = targetZ, vel = 0, integ = (mass * g) / ki`. -/
theorem pid_unique_equilibrium_restores_target
    (mass g kp kd ki targetZ : Rat) (s : PIDState1D) (hm : 0 < mass) (hki : 0 < ki) :
    pidDeriv mass g kp kd ki targetZ s = ⟨0, 0, 0⟩ ↔
      (s.pos = targetZ ∧ s.vel = 0 ∧ s.integ = (mass * g) / ki) := by
  sorry

/-- EXERCISE 7.2: Takeoff amnesia — starting at `⟨targetZ, 0, 0⟩` yields initial acceleration `-g < 0`. -/
theorem pid_amnesia_sags_at_start
    (mass g kp kd ki targetZ : Rat) (hm : 0 < mass) (hg : 0 < g) :
    (pidDeriv mass g kp kd ki targetZ ⟨targetZ, 0, 0⟩).vel = -g ∧
    (pidDeriv mass g kp kd ki targetZ ⟨targetZ, 0, 0⟩).vel < 0 := by
  sorry

/-- EXERCISE 7.3: Along any discrete integrator `I(k+1) = I(k) + dt * (targetZ - z(k))` (`dt > 0`),
if `z(j) ≤ targetZ` for `n` consecutive ticks starting at `k0`, then `I(k0) ≤ I(k0 + n)`. -/
theorem integrator_monotone_without_overshoot
    (targetZ dt : Rat) (z I : Nat → Rat)
    (hdt : 0 < dt) (hStep : ∀ k, I (k + 1) = I k + dt * (targetZ - z k)) (k0 : Nat) :
    ∀ n : Nat, (∀ j, k0 ≤ j → j < k0 + n → z j ≤ targetZ) → I k0 ≤ I (k0 + n) := by
  sorry

/-- EXERCISE 7.4: **Necessary Overshoot Theorem**: if `I(k1) > I_eq` and `I(k2) ≤ I_eq` (`k1 ≤ k2`),
there MUST exist a tick `j ∈ [k1, k2)` where `z(j) > targetZ`! -/
theorem pid_overcharge_requires_overshoot_to_drain
    (targetZ dt I_eq : Rat) (z I : Nat → Rat)
    (hdt : 0 < dt) (hStep : ∀ k, I (k + 1) = I k + dt * (targetZ - z k))
    {k1 k2 : Nat} (hle : k1 ≤ k2) (hOver : I_eq < I k1) (hDrained : I k2 ≤ I_eq) :
    ∃ j : Nat, k1 ≤ j ∧ j < k2 ∧ targetZ < z j := by
  sorry

/-- EXERCISE 7.5: Ceiling windup linear growth — when pinned under `z(k) ≤ zCeil`,
`I(0) + n * dt * (targetZ - zCeil) ≤ I(n)` for all `n`. -/
theorem ceiling_windup_linear_growth
    (targetZ zCeil dt : Rat) (z I : Nat → Rat)
    (hdt : 0 < dt) (hStep : ∀ k, I (k + 1) = I k + dt * (targetZ - z k))
    (hPinned : ∀ k, z k ≤ zCeil) :
    ∀ n : Nat, I 0 + (n : Rat) * dt * (targetZ - zCeil) ≤ I n := by
  sorry

theorem exists_nat_gt_rat (r : Rat) : ∃ N : Nat, r < (N : Rat) := by
  refine ⟨r.floor.toNat + 1, ?_⟩
  have hfl : r < ((r.floor + 1 : Int) : Rat) := Rat.lt_floor_add_one r
  have hle : r.floor + 1 ≤ ((r.floor.toNat + 1 : Nat) : Int) := by omega
  have hle_q : ((r.floor + 1 : Int) : Rat) ≤ (((r.floor.toNat + 1 : Nat) : Int) : Rat) := by
    exact_mod_cast hle
  have hcast : (((r.floor.toNat + 1 : Nat) : Int) : Rat) = ((r.floor.toNat + 1 : Nat) : Rat) := rfl
  grind

/-- EXERCISE 7.6: **Unbounded Integrator Windup**: pinned under `zCeil < targetZ`, an unclamped
integrator exceeds EVERY finite `backlogBound`. -/
theorem unclamped_pid_windup_unbounded
    (targetZ zCeil dt : Rat) (z I : Nat → Rat) (backlogBound : Rat)
    (hdt : 0 < dt) (hCeil : zCeil < targetZ)
    (hStep : ∀ k, I (k + 1) = I k + dt * (targetZ - z k))
    (hPinned : ∀ k, z k ≤ zCeil) :
    ∃ N : Nat, backlogBound < I N := by
  sorry

def clampedPurePidThrust (kp kd ki iMaxForce targetZ : Rat) (s : PIDState1D) : Rat :=
  pdThrust kp kd targetZ s.pos s.vel + clampQ (ki * s.integ) (-iMaxForce) iMaxForce

/-- EXERCISE 7.7: Pure-PID clamping dilemma — if `iMaxForce < totalMass * g`, any resting state
sags by at least `(totalMass * g - iMaxForce) / kp > 0`. -/
theorem purePID_clamp_too_low_forces_sag
    (totalMass g kp kd ki iMaxForce targetZ : Rat) (s : PIDState1D)
    (hkp : 0 < kp) (hClampPos : 0 ≤ iMaxForce) (hTooLow : iMaxForce < totalMass * g)
    (hRestVel : s.vel = 0)
    (hRestForce : clampedPurePidThrust kp kd ki iMaxForce targetZ s - totalMass * g = 0) :
    s.pos ≤ targetZ - (totalMass * g - iMaxForce) / kp ∧ s.pos < targetZ := by
  sorry

/-- EXERCISE 7.8: Anti-windup zero-crossing reset (`I := 0`) drops thrust discontinuously by `-mg`. -/
theorem antiWindup_reset_thrust_drop
    (mass g kp kd ki targetZ vel : Rat) (hki : ki ≠ 0) :
    let sBefore : PIDState1D := ⟨targetZ, vel, (mass * g) / ki⟩
    let sAfter  : PIDState1D := ⟨targetZ, vel, 0⟩
    pidThrust kp kd ki targetZ sAfter - pidThrust kp kd ki targetZ sBefore = -(mass * g) := by
  sorry

def gravityFFPdThrust (nomMass g kp kd targetZ z v : Rat) : Rat :=
  nomMass * g + pdThrust kp kd targetZ z v

/-- EXERCISE 7.9: Gravity Feedforward (`+m_nom * g`) cancels gravity identically, reducing net
force to zero-gravity PD with zero sag and zero integrator state. -/
theorem gravityFF_reduces_to_zero_gravity_PD
    (nomMass g kp kd targetZ : Rat) (s : Kinematic1D)
    (hm : 0 < nomMass) (_hkp : 0 < kp) (hkd : 0 < kd) :
    let netForce := gravityFFPdThrust nomMass g kp kd targetZ s.pos s.vel - nomMass * g
    netForce = pdThrust kp kd targetZ s.pos s.vel ∧
    energyLieDeriv nomMass kp targetZ s netForce = -kd * (s.vel * s.vel) := by
  sorry

def threeStrataThrust (nomMass g kp kd ki residualClamp targetZ : Rat) (s : PIDState1D) : Rat :=
  nomMass * g + pdThrust kp kd targetZ s.pos s.vel +
    clampQ (ki * s.integ) (-residualClamp) residualClamp

/-- EXERCISE 7.10: **3-Strata Division-of-Labor Master Guarantee** (`Gravity FF + PD + Clamped Residual I`):
zero sag for any unknown payload `|Δm| * g ≤ maxPayload * g`, hard universal windup bound,
and strictly smaller clamp ceiling than sag-free pure PID by `nomMass * g > 0`. -/
theorem threeStrata_zero_sag_and_tighter_windup_bound
    (nomMass maxPayload deltaMass g kp kd ki targetZ : Rat)
    (hm : 0 < nomMass) (hMaxP : 0 ≤ maxPayload) (hg : 0 < g) (hki : 0 < ki)
    (hDelta : absQ (deltaMass * g) ≤ maxPayload * g) :
    let residualClamp := maxPayload * g
    let sEq : PIDState1D := ⟨targetZ, 0, (deltaMass * g) / ki⟩
    threeStrataThrust nomMass g kp kd ki residualClamp targetZ sEq - (nomMass + deltaMass) * g = 0 ∧
    (∀ s : PIDState1D, absQ (clampQ (ki * s.integ) (-residualClamp) residualClamp) ≤ residualClamp) ∧
    residualClamp < (nomMass + maxPayload) * g := by
  sorry

-- ============================================================================
-- PART 8: SPECTRAL STABILITY — `ComplexQ`, `Poly4`, VIETA & SCHUR-COHN
-- Source after drilling: `FlightByInvariant/Core/Scalar.lean`, `Act3`, `PoseMimicSpec/DiscreteStablePd`
-- ============================================================================

def pdDiscriminant (mass kp kd : Rat) : Rat := kd * kd - 4 * mass * kp

/-- EXERCISE 8.1: Underdamped regime (`kd² < 4 m kp`, `m > 0`) has no real characteristic roots:
`m s² + kd s + kp > 0` for every `s : Rat`. Hint: complete the square on `4 m (m s² + kd s + kp)`. -/
theorem underdamped_no_real_roots
    (mass kp kd s : Rat) (hm : 0 < mass) (hUnder : pdDiscriminant mass kp kd < 0) :
    0 < mass * s * s + kd * s + kp := by
  sorry

/-- EXERCISE 8.2: Critically damped regime (`kd² = 4 m kp`) factors into a repeated strictly
negative real root `r = -kd / (2 m) < 0`. -/
theorem critically_damped_double_negative_root
    (mass kp kd s : Rat) (hm : 0 < mass) (hkd : 0 < kd) (hCrit : pdDiscriminant mass kp kd = 0) :
    let r := -kd / (2 * mass)
    r < 0 ∧ mass * s * s + kd * s + kp = mass * (s - r) * (s - r) := by
  sorry

@[ext]
structure ComplexQ where
  re : Rat
  im : Rat
  deriving DecidableEq, Repr

namespace ComplexQ
def ofRat (r : Rat) : ComplexQ := ⟨r, 0⟩
instance : Zero ComplexQ := ⟨⟨0, 0⟩⟩
instance : One ComplexQ := ⟨⟨1, 0⟩⟩
def add (z w : ComplexQ) : ComplexQ := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : ComplexQ) : ComplexQ := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : ComplexQ) : ComplexQ :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
instance : Add ComplexQ := ⟨add⟩
instance : Sub ComplexQ := ⟨sub⟩
instance : Mul ComplexQ := ⟨mul⟩
@[simp] theorem zero_re : (0 : ComplexQ).re = 0 := rfl
@[simp] theorem zero_im : (0 : ComplexQ).im = 0 := rfl
@[simp] theorem ofRat_re (r : Rat) : (ofRat r).re = r := rfl
@[simp] theorem ofRat_im (r : Rat) : (ofRat r).im = 0 := rfl
@[simp] theorem add_re (z w : ComplexQ) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : ComplexQ) : (z + w).im = z.im + w.im := rfl
@[simp] theorem sub_re (z w : ComplexQ) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : ComplexQ) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : ComplexQ) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : ComplexQ) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] def sq (z : ComplexQ) : ComplexQ := z * z
@[simp] def cube (z : ComplexQ) : ComplexQ := z * z * z
@[simp] def pow4 (z : ComplexQ) : ComplexQ := (z * z) * (z * z)
def IsHurwitzRoot (z : ComplexQ) : Prop := z.re < 0
def IsUnstableRoot (z : ComplexQ) : Prop := 0 < z.re
end ComplexQ

structure Poly4 where
  c3 : Rat
  c2 : Rat
  c1 : Rat
  c0 : Rat
  deriving DecidableEq, Repr

namespace Poly4
@[simp] def eval (p : Poly4) (s : ComplexQ) : ComplexQ :=
  ComplexQ.pow4 s + ComplexQ.ofRat p.c3 * ComplexQ.cube s +
  ComplexQ.ofRat p.c2 * ComplexQ.sq s + ComplexQ.ofRat p.c1 * s + ComplexQ.ofRat p.c0
@[simp] def evalFactored (r1 r2 r3 r4 s : ComplexQ) : ComplexQ :=
  (s - r1) * (s - r2) * (s - r3) * (s - r4)
def HasRoots (p : Poly4) (r1 r2 r3 r4 : ComplexQ) : Prop :=
  ∀ s : ComplexQ, evalFactored r1 r2 r3 r4 s = p.eval s
end Poly4

/-- EXERCISE 8.3: **Vieta's Root-Sum Theorem** for monic degree-4 polynomials:
`r1 + r2 + r3 + r4 = -c3`. Hint: instantiate `h` at `0, 1, -1, 2` (Vandermonde interpolation) + `grind`. -/
theorem poly4_vieta_root_sum (p : Poly4) (r1 r2 r3 r4 : ComplexQ)
    (h : p.HasRoots r1 r2 r3 r4) :
    r1.re + r2.re + r3.re + r4.re = -p.c3 ∧
    r1.im + r2.im + r3.im + r4.im = 0 := by
  sorry

/-- EXERCISE 8.4: Every root in a factorization evaluates `p.eval rᵢ = 0`. -/
theorem poly4_eval_root_eq_zero (p : Poly4) (r1 r2 r3 r4 : ComplexQ)
    (h : p.HasRoots r1 r2 r3 r4) :
    p.eval r1 = 0 ∧ p.eval r2 = 0 ∧ p.eval r3 = 0 ∧ p.eval r4 = 0 := by
  sorry

def singleLayerPoly4 (g inertiaJ kp kd : Rat) : Poly4 :=
  { c3 := 0, c2 := 0, c1 := (g * kd) / inertiaJ, c0 := (g * kp) / inertiaJ }

/-- EXERCISE 8.5: Single-layer lateral position-to-torque PD is NEVER Hurwitz stable (`c3 = 0`). -/
theorem singleLayer_never_hurwitz_stable
    (g inertiaJ kp kd : Rat) (r1 r2 r3 r4 : ComplexQ)
    (hRoots : (singleLayerPoly4 g inertiaJ kp kd).HasRoots r1 r2 r3 r4) :
    ¬ (ComplexQ.IsHurwitzRoot r1 ∧ ComplexQ.IsHurwitzRoot r2 ∧
       ComplexQ.IsHurwitzRoot r3 ∧ ComplexQ.IsHurwitzRoot r4) := by
  sorry

/-- EXERCISE 8.6: For any active gain (`0 < kp`), single-layer control has at least one strictly
unstable eigenvalue (`Re(rᵢ) > 0`). -/
theorem singleLayer_has_strictly_unstable_eigenvalue
    (g inertiaJ kp kd : Rat) (r1 r2 r3 r4 : ComplexQ)
    (hg : 0 < g) (hJ : 0 < inertiaJ) (hkp : 0 < kp)
    (hRoots : (singleLayerPoly4 g inertiaJ kp kd).HasRoots r1 r2 r3 r4) :
    ComplexQ.IsUnstableRoot r1 ∨ ComplexQ.IsUnstableRoot r2 ∨
    ComplexQ.IsUnstableRoot r3 ∨ ComplexQ.IsUnstableRoot r4 := by
  sorry

def droneCsAttitudeAxisTorque (kpOuter kpRate kdRate angleErr omega : Rat) : Rat :=
  let targetRate := angleErr * kpOuter
  let rateError  := targetRate - omega
  (rateError * kpRate) - (omega * kdRate)

/-- EXERCISE 8.7: `Drone.cs`'s inner attitude cascade reduces to rotational PD with
`kpEff = kpRate * kpOuter > 0` and `kdEff = kpRate + kdRate > 0`. -/
theorem droneCsAttitude_is_rotational_PD
    (kpOuter kpRate kdRate angleErr omega : Rat)
    (hOuter : 0 < kpOuter) (hRateP : 0 < kpRate) (hRateD : 0 ≤ kdRate) :
    let kpEff := kpRate * kpOuter
    let kdEff := kpRate + kdRate
    droneCsAttitudeAxisTorque kpOuter kpRate kdRate angleErr omega =
      kpEff * angleErr - kdEff * omega ∧ 0 < kpEff ∧ 0 < kdEff := by
  sorry

def cascadedPoly4 (g inertiaJ kpInner kdInner kpOuterX kdOuterX : Rat) : Poly4 :=
  { c3 := kdInner / inertiaJ
    c2 := kpInner / inertiaJ
    c1 := (g * kpInner * kdOuterX) / inertiaJ
    c0 := (g * kpInner * kpOuterX) / inertiaJ }

def IsRouthHurwitz4 (p : Poly4) : Prop :=
  0 < p.c3 ∧ 0 < p.c2 ∧ 0 < p.c1 ∧ 0 < p.c0 ∧
  0 < p.c3 * p.c2 * p.c1 - p.c3 * p.c3 * p.c0 - p.c1 * p.c1

/-- EXERCISE 8.8: Two-layer cascaded control restores Hurwitz stability with exact eigenvalues
`(-1, -2, -3, -4)` for ANY `g > 0, inertiaJ > 0`. -/
theorem cascaded_restores_hurwitz_stability (g inertiaJ : Rat) (hg : 0 < g) (hJ : 0 < inertiaJ) :
    let p := cascadedPoly4 g inertiaJ (35 * inertiaJ) (10 * inertiaJ) (24 / (35 * g)) (50 / (35 * g))
    IsRouthHurwitz4 p ∧
    p.HasRoots (ComplexQ.ofRat (-1)) (ComplexQ.ofRat (-2)) (ComplexQ.ofRat (-3)) (ComplexQ.ofRat (-4)) := by
  sorry

/-- EXERCISE 8.9: Bounded-tilt non-inversion safety invariant: clamping `θ_cmd ∈ [-maxTilt, maxTilt]`
with rotational energy `E_rot ≤ ½ kpInner * margin²` and `maxTilt + margin < flipAngle` guarantees
`|θ| < flipAngle` strictly. -/
theorem cascaded_bounded_tilt_prevents_flip
    (inertiaJ kpInner kdInner rawCmd maxTilt margin flipAngle theta omega : Rat)
    (hJ : 0 < inertiaJ) (hKP : 0 < kpInner) (_hKD : 0 < kdInner)
    (hMax : 0 ≤ maxTilt) (hMargin : 0 ≤ margin)
    (hSafe : maxTilt + margin < flipAngle)
    (hEnergy : energyLedger inertiaJ kpInner (clampQ rawCmd (-maxTilt) maxTilt) ⟨theta, omega⟩ ≤
               (1 / 2) * kpInner * margin * margin) :
    absQ theta < flipAngle := by
  sorry

/-- EXERCISE 8.10: Unconditional Schur-Cohn stability of Stable-PD (`PoseMimicSpec/DiscreteStablePd.lean`):
for all `α > 0, β ≥ 0`, `0 < det < 1`, `1 - tr + det > 0`, and `1 + tr + det > 0`.
(Notice `tr` and `det` are `let`-bound here — you will close this audit gap in Part 10!) -/
theorem stablePd_schur_cohn (α β : Rat) (hα : 0 < α) (hβ : 0 ≤ β) :
    let D := 1 + β + α
    let tr := (2 + β) / D
    let det := 1 / D
    (0 < det ∧ det < 1) ∧ (0 < 1 - tr + det) ∧ (0 < 1 + tr + det) := by
  sorry

-- ============================================================================
-- PART 9: HARDWARE MIXERS, 3-ROTOR FAULT REALLOCATION & MOTOR-LAG CONTRACTION
-- Source after drilling: `flight-by-invariant/FlightByInvariant/Hardware/QuadcopterDroneCS.lean`
-- ============================================================================

@[ext]
structure MotorQuad where
  fl : Rat
  fr : Rat
  bl : Rat
  br : Rat
  deriving DecidableEq, Repr

def mix4Rotor (armLength yawDrag baseThrust : Rat) (torqueCmd : Vec3) : MotorQuad :=
  let pitchMix := torqueCmd.x / (4 * armLength)
  let rollMix  := torqueCmd.z / (4 * armLength)
  let yawMix   := torqueCmd.y / (4 * yawDrag)
  { fl := baseThrust + pitchMix - rollMix + yawMix
    fr := baseThrust + pitchMix + rollMix - yawMix
    bl := baseThrust - pitchMix - rollMix - yawMix
    br := baseThrust - pitchMix + rollMix + yawMix }

def aeroTotalThrust (m : MotorQuad) : Rat := m.fl + m.fr + m.bl + m.br

def aeroTorqueLocal (armLength yawDrag : Rat) (m : MotorQuad) : Vec3 :=
  { x := (m.fl + m.fr - m.bl - m.br) * armLength
    y := (m.fl + m.br - m.fr - m.bl) * yawDrag
    z := (m.fr + m.br - m.fl - m.bl) * armLength }

/-- EXERCISE 9.1: 4-rotor X-mixer is an exact right-inverse for total thrust and 3-axis torque. -/
theorem mix4Rotor_reconstructs_thrust_and_torque
    (armLength yawDrag baseThrust : Rat) (torqueCmd : Vec3)
    (hArm : 0 < armLength) (hYaw : 0 < yawDrag) :
    let cmd := mix4Rotor armLength yawDrag baseThrust torqueCmd
    aeroTotalThrust cmd = 4 * baseThrust ∧
    aeroTorqueLocal armLength yawDrag cmd = torqueCmd := by
  sorry

def shiftMotorQuad (m : MotorQuad) (delta : Rat) : MotorQuad :=
  ⟨m.fl + delta, m.fr + delta, m.bl + delta, m.br + delta⟩

/-- EXERCISE 9.2: Shifting all 4 motors uniformly leaves 3-axis differential torque 100% invariant. -/
theorem shiftMotorQuad_preserves_torque (armLength yawDrag : Rat) (m : MotorQuad) (delta : Rat) :
    aeroTorqueLocal armLength yawDrag (shiftMotorQuad m delta) =
      aeroTorqueLocal armLength yawDrag m ∧
    aeroTotalThrust (shiftMotorQuad m delta) = aeroTotalThrust m + 4 * delta := by
  sorry

/-- Column-stored 3×3 matrix for 3-rotor control allocation (`Drone.cs`). -/
@[ext]
structure Mat3 where
  c0 : Vec3
  c1 : Vec3
  c2 : Vec3
  deriving DecidableEq, Repr

namespace Mat3
@[simp] def mulVec (M : Mat3) (v : Vec3) : Vec3 :=
  ⟨M.c0.x * v.x + M.c1.x * v.y + M.c2.x * v.z,
   M.c0.y * v.x + M.c1.y * v.y + M.c2.y * v.z,
   M.c0.z * v.x + M.c1.z * v.y + M.c2.z * v.z⟩
@[simp] def det (M : Mat3) : Rat :=
  M.c0.x * (M.c1.y * M.c2.z - M.c2.y * M.c1.z) -
  M.c1.x * (M.c0.y * M.c2.z - M.c2.y * M.c0.z) +
  M.c2.x * (M.c0.y * M.c1.z - M.c1.y * M.c0.z)
end Mat3

def allocator3Rotor (p1 p2 p3 : Vec3) : Mat3 :=
  ⟨⟨1, -p1.z, p1.x⟩, ⟨1, -p2.z, p2.x⟩, ⟨1, -p3.z, p3.x⟩⟩

/-- EXERCISE 9.3: Losing rotor BR on a symmetric X-quad (`L > 0`) leaves a strictly nonsingular
3-rotor allocator with `det = 4 * L² > 0`. -/
theorem threeRotor_noBR_det (L : Rat) (hL : 0 < L) :
    let alloc := allocator3Rotor ⟨-L, 0, -L⟩ ⟨L, 0, -L⟩ ⟨-L, 0, L⟩
    alloc.det = 4 * L * L ∧ 0 < alloc.det := by
  sorry

/-- EXERCISE 9.4: **Why Unshifted 3-Rotor Hover Fails at the Motor Floor**:
Without CoM shift, any hover solution `alloc * f = (T, 0, 0)` on `(FL, FR, BL)` forces `f_FL = 0`,
pinning rotor FL at the `0 N` unidirectional saturation floor! -/
theorem threeRotor_unshifted_hover_hits_zero_floor (L T : Rat) (hL : 0 < L) (f : Vec3)
    (hHover : (allocator3Rotor ⟨-L, 0, -L⟩ ⟨L, 0, -L⟩ ⟨-L, 0, L⟩).mulVec f = ⟨T, 0, 0⟩) :
    f.x = 0 ∧ f.y = T / 2 ∧ f.z = T / 2 := by
  sorry

/-- EXERCISE 9.5: **Why `Drone.cs` CoM Shift Fixes 3-Rotor Hover**:
Shifting surviving rotor coordinates by `(+δ, 0, +δ)` (`0 < δ < L`) yields a unique hover solution
with ALL THREE surviving motors strictly positive (`0 < f_FL, 0 < f_FR, 0 < f_BL`)! -/
theorem threeRotor_comShift_strictly_positive_hover
    (L delta T : Rat) (hDeltaPos : 0 < delta) (hDeltaLt : delta < L) (hT : 0 < T) :
    let alloc := allocator3Rotor ⟨-L + delta, 0, -L + delta⟩ ⟨L + delta, 0, -L + delta⟩ ⟨-L + delta, 0, L + delta⟩
    let fSol : Vec3 := ⟨(delta / L) * T, ((L - delta) / (2 * L)) * T, ((L - delta) / (2 * L)) * T⟩
    alloc.mulVec fSol = ⟨T, 0, 0⟩ ∧ 0 < fSol.x ∧ 0 < fSol.y ∧ 0 < fSol.z := by
  sorry

def stepMotorLag (actual cmd maxThrust motorTimeConst dt : Rat) : Rat :=
  let target := clampQ cmd 0 maxThrust
  clampQ (actual + (target - actual) * motorTimeConst * dt) 0 maxThrust

/-- EXERCISE 9.6: First-order motor lag always outputs thrust inside `[0, maxThrust]`. -/
theorem stepMotorLag_bounds (actual cmd maxThrust tau dt : Rat) (hMax : 0 ≤ maxThrust) :
    0 ≤ stepMotorLag actual cmd maxThrust tau dt ∧
    stepMotorLag actual cmd maxThrust tau dt ≤ maxThrust := by
  sorry

/-- EXERCISE 9.7: When `actual ∈ [0, maxThrust]` and `0 < tau * dt ≤ 1`, motor lag contracts
tracking error strictly by `(1 - tau * dt)`. -/
theorem stepMotorLag_contraction
    (actual cmd maxThrust tau dt : Rat)
    (hMax : 0 ≤ maxThrust) (hActLo : 0 ≤ actual) (hActHi : actual ≤ maxThrust)
    (hAlphaPos : 0 < tau * dt) (hAlphaLe : tau * dt ≤ 1) :
    let target := clampQ cmd 0 maxThrust
    stepMotorLag actual cmd maxThrust tau dt - target = (1 - tau * dt) * (actual - target) := by
  sorry

def winchReducedMass (mDrone mLoad : Rat) : Rat := (mDrone * mLoad) / (mDrone + mLoad)

/-- EXERCISE 9.8: Two-body reduced mass satisfies `mEff > 0` and `1 / mEff = 1 / mDrone + 1 / mLoad`. -/
theorem winchReducedMass_reciprocal_identity (mDrone mLoad : Rat) (hD : 0 < mDrone) (hL : 0 < mLoad) :
    0 < winchReducedMass mDrone mLoad ∧
    1 / winchReducedMass mDrone mLoad = 1 / mDrone + 1 / mLoad := by
  sorry

/-- EXERCISE 9.9: Winch tension feedforward (`antiPayloadThrust`) cancels downward cable tension
identically across `intactCount ≥ 1` intact motors tilted at `clampedTilt > 0`. -/
theorem winch_antiPayloadThrust_cancels_downward_tension
    (springForceY clampedTilt : Rat) (intactCount : Nat)
    (hDown : springForceY ≤ 0) (hTilt : 0 < clampedTilt) (hIntact : 1 ≤ intactCount) :
    let ff := if 0 ≤ -springForceY then -springForceY else 0
    let perMotor := ff / ((intactCount : Rat) * clampedTilt)
    ((intactCount : Rat) * perMotor) * clampedTilt + springForceY = 0 := by
  sorry

def PassesAnomalyDetector (winchForceMag : Rat) (motors : MotorQuad) (maxMotorThrust : Rat) (q : Quat) : Prop :=
  winchForceMag * winchForceMag ≤ 20000 * 20000 ∧
  (0 ≤ motors.fl ∧ motors.fl ≤ maxMotorThrust) ∧
  (0 ≤ motors.fr ∧ motors.fr ≤ maxMotorThrust) ∧
  (0 ≤ motors.bl ∧ motors.bl ≤ maxMotorThrust) ∧
  (0 ≤ motors.br ∧ motors.br ≤ maxMotorThrust) ∧
  absQ (q.normSq - 1) ≤ 1 / 20

/-- EXERCISE 9.10: Structural guards (`clampQ`, `stepMotorLag`, `UnitQuat`) satisfy `PassesAnomalyDetector`
by construction! -/
theorem droneCs_structural_guards_prevent_anomalies
    (rawCableForce maxMotorThrust tau dt : Rat)
    (actualMotors cmdMotors : MotorQuad) (orientation : UnitQuat) (hMax : 0 ≤ maxMotorThrust) :
    let clampedWinch := clampQ rawCableForce 0 15000
    let nextMotors : MotorQuad :=
      { fl := stepMotorLag actualMotors.fl cmdMotors.fl maxMotorThrust tau dt
        fr := stepMotorLag actualMotors.fr cmdMotors.fr maxMotorThrust tau dt
        bl := stepMotorLag actualMotors.bl cmdMotors.bl maxMotorThrust tau dt
        br := stepMotorLag actualMotors.br cmdMotors.br maxMotorThrust tau dt }
    PassesAnomalyDetector clampedWinch nextMotors maxMotorThrust orientation.val := by
  sorry

-- ============================================================================
-- PART 10: SPECIFICATION AUDIT CLINIC — AUDITING YOUR AI-GENERATED FORMALIZATIONS!
-- Closing real spec gaps found in `PoseMimicSpec` and `FlightByInvariant`.
-- ============================================================================

-- AUDIT A: Non-Vacuity Witnesses (closing `PoseMimicSpec/OrderedField.lean`'s uninstantiated class gap!)
-- Without a concrete instance, an inconsistent axiom in `OrderedField K` would make EVERY theorem
-- in `PoseMimicSpec` compile with 0 sorrys and 0 axioms while being vacuously true!

instance : HasZero Rat := ⟨(0 : Rat)⟩
instance : HasOne Rat := ⟨(1 : Rat)⟩

/-- EXERCISE 10.1 (Audit A1 — Non-Vacuity of `OrderedField`): Construct a concrete `OrderedField Rat`
witness proving all 21 axioms of `OrderedField` are simultaneously satisfiable! -/
@[instance_reducible]
def ratOrderedField : OrderedField Rat := by
  sorry

/-- EXERCISE 10.2 (Audit A2 — Non-Vacuity of `DecayKernel`): Construct a concrete exact rational
`DecayKernel Rat` (`fun x => if x < 0 then 1 - x else 1 / (1 + x)`) under `ratOrderedField`,
proving `DecayKernel` is non-vacuous without needing transcendental `Real.exp`! -/
def ratDecayKernel : @DecayKernel Rat ratOrderedField := by
  sorry

/-- EXERCISE 10.3 (Audit A3 — Non-Vacuity of `RigidGroup`): Construct a concrete `RigidGroup UnitCircle`
(planar rotations `SO(2)`) proving `RigidGroup` is non-vacuous! -/
@[instance_reducible]
def unitCircleRigidGroup : RigidGroup UnitCircle := by
  sorry

-- AUDIT B: Closing Unlinked `let`-Binding Gaps (`PoseMimicSpec/DiscreteStablePd.lean`)
-- In `stablePd_schur_cohn`, `tr` and `det` were hardcoded `let`s, NOT derived from `stablePdStep`!
-- Here we derive the exact 2×2 transition matrix DIRECTLY from `stablePdStep` so any bug in
-- `stablePdStep` immediately breaks the Schur-Cohn proof!

structure Mat2 where
  a11 : Rat
  a12 : Rat
  a21 : Rat
  a22 : Rat
  deriving DecidableEq, Repr

def Mat2.apply (M : Mat2) (s : JointState) : JointState :=
  ⟨M.a11 * s.theta + M.a12 * s.y, M.a21 * s.theta + M.a22 * s.y⟩

def Mat2.trace (M : Mat2) : Rat := M.a11 + M.a22
def Mat2.det   (M : Mat2) : Rat := M.a11 * M.a22 - M.a12 * M.a21

def stablePdMatrix (α β : Rat) : Mat2 :=
  let D := 1 + β + α
  { a11 := (1 + β) / D, a12 := 1 / D
    a21 := -α / D,      a22 := 1 / D }

/-- EXERCISE 10.4 (Audit B1): Prove `stablePdMatrix α β` is the EXACT linear operator of
`stablePdStep α β` on every `JointState`! -/
theorem stablePd_is_linear_map (α β : Rat) (hα : 0 < α) (hβ : 0 ≤ β) (s : JointState) :
    stablePdStep α β s = (stablePdMatrix α β).apply s := by
  sorry

/-- EXERCISE 10.5 (Audit B2): Prove `trace` of the derived matrix equals `(2 + β) / (1 + β + α)`. -/
theorem stablePd_matrix_trace_eq (α β : Rat) (hα : 0 < α) (hβ : 0 ≤ β) :
    (stablePdMatrix α β).trace = (2 + β) / (1 + β + α) := by
  sorry

/-- EXERCISE 10.6 (Audit B3): Prove `det` of the derived matrix equals `1 / (1 + β + α)`. -/
theorem stablePd_matrix_det_eq (α β : Rat) (hα : 0 < α) (hβ : 0 ≤ β) :
    (stablePdMatrix α β).det = 1 / (1 + β + α) := by
  sorry

-- AUDIT C: Catching Epistemic Shortcuts (`FlightByInvariant/Act1`'s `closedLoopAckTransport`)
-- Remember Exercise 5.7? `closedLoopAckTransport.plant` cheated by setting `senderAssumedDelivered := newPeer`
-- atomically! On a real async network, the ACK packet can ALSO be dropped (`ackDelivered = false`).

structure AsyncAckWorld where
  senderAcked        : Nat
  peerActualReceived : Nat
  dataDelivered      : Bool
  ackDelivered       : Bool
  deriving DecidableEq, Repr

/-- What the sender can actually observe after sending 1 packet: did an ACK arrive? -/
def senderObs (w : AsyncAckWorld) : Nat × Bool :=
  (w.senderAcked, w.dataDelivered && w.ackDelivered)

def asyncPeerAfter (w : AsyncAckWorld) : Nat :=
  if w.dataDelivered then w.peerActualReceived + 1 else w.peerActualReceived

/-- EXERCISE 10.7 (Audit C1 — Epistemic Indistinguishability): Construct two worlds (`data=true, ack=false`
vs `data=false, ack=false`) that produce the EXACT SAME `senderObs`, while `asyncPeerAfter` differs! -/
theorem asyncAck_epistemic_indistinguishability (k : Nat) :
    let wLostAck  : AsyncAckWorld := ⟨k, k, true,  false⟩
    let wLostData : AsyncAckWorld := ⟨k, k, false, false⟩
    senderObs wLostAck = senderObs wLostData ∧
    asyncPeerAfter wLostAck ≠ asyncPeerAfter wLostData := by
  sorry

/-- EXERCISE 10.8 (Audit C2 — Impossibility of Exact Sync): No sender decision function
`nextSender : Nat × Bool → Nat` observing only `senderObs` can maintain `nextSender = asyncPeerAfter`
across all async lossy-ACK worlds! -/
theorem asyncAck_impossible_exact_sync (nextSender : Nat × Bool → Nat) :
    ¬ (∀ w : AsyncAckWorld, nextSender (senderObs w) = asyncPeerAfter w) := by
  sorry

def honestAsyncAckStep (dataDelivered ackDelivered : Bool) (s : TransportState) : TransportState :=
  let newPeer := if dataDelivered then s.peerActualReceived + 1 else s.peerActualReceived
  let newAck  := if dataDelivered && ackDelivered then s.senderAssumedDelivered + 1 else s.senderAssumedDelivered
  { senderAssumedDelivered := newAck, peerActualReceived := newPeer }

/-- EXERCISE 10.9 (Audit C3 — The Honest Distributed Invariant): Under lossy data AND lossy ACKs,
exact equality is impossible, but the monotonic lower-bound invariant
`senderAssumedDelivered ≤ peerActualReceived` IS preserved forever! -/
theorem asyncAck_safe_lower_bound_invariant
    (dataDelivered ackDelivered : Bool) (s : TransportState)
    (hInv : s.senderAssumedDelivered ≤ s.peerActualReceived) :
    let s' := honestAsyncAckStep dataDelivered ackDelivered s
    s'.senderAssumedDelivered ≤ s'.peerActualReceived := by
  sorry

-- AUDIT D: Linking `IsRouthHurwitz4` to Actual Roots + Kernel-Verified Trace & `#print axioms`

/-- EXERCISE 10.10 (Audit D1): Prove that if `p : Poly4` has 4 real Hurwitz roots (`r1, r2, r3, r4 < 0`),
then ALL FOUR coefficients `c3, c2, c1, c0` are strictly positive!
Hint: Evaluate `h` at `0, 1, -1, 2` (or inspect `evalFactored` at `s = 0` for `c0`, etc.) and use `mul_pos_q`. -/
theorem routhHurwitz_coeffs_pos_of_real_hurwitz_roots
    (p : Poly4) (a b c d : Rat)
    (ha : a < 0) (hb : b < 0) (hc : c < 0) (hd : d < 0)
    (h : p.HasRoots (ComplexQ.ofRat a) (ComplexQ.ofRat b) (ComplexQ.ofRat c) (ComplexQ.ofRat d)) :
    0 < p.c3 ∧ 0 < p.c2 ∧ 0 < p.c1 ∧ 0 < p.c0 := by
  sorry

/-- Exact fixed-point (milli-Newton) motor-lag filter (`alpha = 1/2` per tick) for pure-kernel `decide`. -/
def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

def stepMotorLagMilli (maxMilli : Int) (actualMilli cmdMilli : Int) : Int :=
  let target := clampInt cmdMilli 0 maxMilli
  clampInt (actualMilli + (target - actualMilli) / 2) 0 maxMilli

def runMotorLagMilli (maxMilli : Int) (actualMilli : Int) : List Int → Int
  | [] => actualMilli
  | cmd :: rest => runMotorLagMilli maxMilli (stepMotorLagMilli maxMilli actualMilli cmd) rest

/-- EXERCISE 10.11 (Audit D2 — Pure-Kernel Executable Trace Verification):
Verify by `decide` (zero `Float`, zero `native_decide`, zero axioms!) that 4 ticks of fixed-point
`stepMotorLagMilli` (`max = 40000 mN`, starting at `0 mN`, commands `[20000, 20000, 100000, -5000]`)
hit `10000 mN` on tick 1, `15000 mN` on tick 2, and stay strictly inside `[0, 40000]` after all 4 ticks. -/
theorem motorLag_trace_kernel_verified :
    stepMotorLagMilli 40000 0 20000 = 10000 ∧
    stepMotorLagMilli 40000 10000 20000 = 15000 ∧
    0 ≤ runMotorLagMilli 40000 0 [20000, 20000, 100000, -5000] ∧
    runMotorLagMilli 40000 0 [20000, 20000, 100000, -5000] ≤ 40000 := by
  sorry

end AlgebraicSpecsControlInvariants
