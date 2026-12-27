/-
  MetastableByDesign.Foundations
  =====================================================
  28 progressive drills (`sorry`), ordered from 1-line tool combinators
  up through trap/simulation algebra and the bottom meta-theorems.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace MetastableByDesign
namespace Foundations

universe u v u₁ u₂ u₃

-- ============================================================================
-- PART 1: `Star` COMBINATORS & INVERSION (DRILLS 1 – 10)
-- ============================================================================

/-- A labeled transition system (inductive state machine specification) over
    state space `State` and transition labels `Action`. -/
structure LTS (State : Type u) (Action : Type v) : Type (max u v) where
  init : State → Prop
  step : State → Action → State → Prop

/-- Reflexive-transitive closure of a labeled transition relation `step`,
    indexed by the finite trace of actions `List Action`. -/
inductive Star {State : Type u} {Action : Type v}
    (step : State → Action → State → Prop) : State → List Action → State → Prop where
  | refl (s : State) : Star step s [] s
  | head {s₁ s₂ s₃ : State} {a : Action} {tr : List Action} :
      step s₁ a s₂ → Star step s₂ tr s₃ → Star step s₁ (a :: tr) s₃

namespace Star

/-- DRILL 1 (`Star.single`): A single transition forms a 1-action trace. -/
theorem single {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop} {s₁ s₂ : State} {a : Action}
    (h : step s₁ a s₂) : Star step s₁ [a] s₂ := by
  apply Star.head (s₂ := s₂)
  · assumption
  · exact refl s₂

/-- DRILL 2 (`Star.trans`): Concatenation of two execution traces. -/
theorem trans {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop}
    {s₁ s₂ s₃ : State} {tr₁ tr₂ : List Action}
    (h₁ : Star step s₁ tr₁ s₂) (h₂ : Star step s₂ tr₂ s₃) :
    Star step s₁ (tr₁ ++ tr₂) s₃ := by
  induction tr₁ generalizing s₁ with
  | nil => match h₁ with
           | Star.refl s => assumption
  | cons a tr ih =>
    match h₁ with
    | @Star.head _ _  _ _ _ _ _ _ h1 h2 =>
      exact Star.head h1 (ih h2)

/-- DRILL 3 (`Star.snoc`): Right-append a single transition onto an execution trace.
    Hint: Zero induction—compose `trans` and `single`. -/
theorem snoc {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop}
    {s₁ s₂ s₃ : State} {tr : List Action} {a : Action}
    (h₁ : Star step s₁ tr s₂) (h₂ : step s₂ a s₃) :
    Star step s₁ (tr ++ [a]) s₃ := by
  induction tr generalizing s₁ with
  | nil          =>
    have h₂' := single h₂
    apply trans
    · exact h₁
    · exact h₂'
  | cons a' tr' ih =>
    match h₁ with
    | Star.head hstep hstar =>
      have ih' := ih hstar
      exact Star.head hstep ih'

/-- DRILL 4 (`Star.mono`): Monotonicity of traces with respect to sub-relations. -/
theorem mono {State : Type u} {Action : Type v}
    {step₁ step₂ : State → Action → State → Prop}
    (hSub : ∀ s a s', step₁ s a s' → step₂ s a s')
    {s₁ s₂ : State} {tr : List Action}
    (h : Star step₁ s₁ tr s₂) : Star step₂ s₁ tr s₂ := by
  induction h with
  | refl => exact Star.refl _
  | head hstep hstar ih =>
    apply Star.head
    · exact hSub _ _ _ hstep
    · exact ih

/-- DRILL 5 (`Star.preserve`): Any predicate closed under single transitions
    is preserved across all finite traces. -/
theorem preserve {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop} {P : State → Prop}
    (hClosed : ∀ s a s', P s → step s a s' → P s')
    {s₁ s₂ : State} {tr : List Action}
    (hInit : P s₁) (hTrace : Star step s₁ tr s₂) : P s₂ := by
  induction hTrace with
  | refl => assumption
  | head hstep hstar ih =>
    apply ih
    clear ih
    exact hClosed _ _ _ hInit hstep

/-- DRILL 6 (`Star.preserve_and`): Conjunction of two closed predicates is
    preserved along traces.
    Hint: Zero induction—port-match `preserve` twice. -/
theorem preserve_and {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop} {P Q : State → Prop}
    (hP : ∀ s a s', P s → step s a s' → P s')
    (hQ : ∀ s a s', Q s → step s a s' → Q s')
    {s₁ s₂ : State} {tr : List Action}
    (hInit : P s₁ ∧ Q s₁) (hTrace : Star step s₁ tr s₂) :
    P s₂ ∧ Q s₂ := by
  induction hTrace with
  | refl => assumption
  | head hstep hstar ih =>
    apply ih
    clear ih
    constructor
    · apply hP _ _ _ hInit.left hstep
    · apply hQ _ _ _ hInit.right hstep

/-- DRILL 7 (`Star.frozen_metric`): If a state metric `f` is unchanged across
    every transition out of `P`, and `P` is closed under `step`, then `f`
    remains frozen along every trace from `P`. -/
theorem frozen_metric {State : Type u} {Action : Type v} {Val : Type}
    {step : State → Action → State → Prop} {P : State → Prop} {f : State → Val}
    (hClosed : ∀ s a s', P s → step s a s' → P s')
    (hFrozen : ∀ s a s', P s → step s a s' → f s' = f s)
    {s₁ s₂ : State} {tr : List Action}
    (hP : P s₁) (hTrace : Star step s₁ tr s₂) : f s₂ = f s₁ := by
  induction hTrace with
  | refl => rfl
  | head hstep hstar ih =>
    have hClosed' := hClosed _ _ _ hP hstep
    have ih' := ih hClosed'
    rw [ih']
    clear ih hClosed ih'
    exact hFrozen _ _ _ hP hstep

/-- DRILL 8 (`Star.nonincreasing_nat`): If `Φ` never increases along `step`,
    then `Φ s₂ ≤ Φ s₁` for every trace from `s₁` to `s₂`. -/
theorem nonincreasing_nat {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop} {Φ : State → Nat}
    (hMono : ∀ s a s', step s a s' → Φ s' ≤ Φ s)
    {s₁ s₂ : State} {tr : List Action}
    (hTrace : Star step s₁ tr s₂) : Φ s₂ ≤ Φ s₁ := by
  induction hTrace with
  | refl => omega
  | head hstep hstar ih =>
    have hMono' := hMono _ _ _ hstep
    omega

/-- DRILL 9 (`Star.nil_iff`): Empty-trace inversion.
    An empty trace connects `s₁` to `s₂` if and only if `s₁ = s₂`. -/
theorem nil_iff {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop} {s₁ s₂ : State} :
    Star step s₁ [] s₂ ↔ s₁ = s₂ := by
  constructor
  · intro h
    match h with
    | Star.refl _ => rfl
  · intro h
    rw [h]
    exact Star.refl _

/-- DRILL 10 (`Star.cons_iff`): One-step trace inversion.
    A trace `a :: tr` from `s₁` to `s₃` splits at some intermediate state `s₂`. -/
theorem cons_iff {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop} {s₁ s₃ : State}
    {a : Action} {tr : List Action} :
    Star step s₁ (a :: tr) s₃ ↔ ∃ s₂, step s₁ a s₂ ∧ Star step s₂ tr s₃ := by
  constructor
  · intro hstep
    match hstep with
    | head hstep hstar =>
      exact ⟨_, hstep, hstar⟩
  · intro ⟨s2, h1, h2⟩
    exact Star.head h1 h2

end Star

-- ============================================================================
-- PART 2: `Reachable` & `LTS.IsInvariant` MECHANICS (DRILLS 11 – 16)
-- ============================================================================

/-- Inductive reachability predicate of an `LTS`. -/
inductive Reachable {State : Type u} {Action : Type v}
    (M : LTS State Action) : State → Prop where
  | init {s : State} : M.init s → Reachable M s
  | step {s s' : State} {a : Action} : Reachable M s → M.step s a s' → Reachable M s'

namespace LTS

/-- `P` is a state invariant of `M` if it holds at every reachable state. -/
def IsInvariant {State : Type u} {Action : Type v}
    (M : LTS State Action) (P : State → Prop) : Prop :=
  ∀ s, Reachable M s → P s

/-- DRILL 11 (`LTS.prove_invariant`): Standard strengthened inductive invariance principle. -/
theorem prove_invariant {State : Type u} {Action : Type v}
    (M : LTS State Action) (P : State → Prop)
    (hInit : ∀ s, M.init s → P s)
    (hStep : ∀ s a s', Reachable M s → P s → M.step s a s' → P s') :
    M.IsInvariant P := by
  unfold IsInvariant
  intro s hr
  induction hr with
  | init hinit => exact hInit _ hinit
  | step hrinit hrstep ih => exact hStep _ _ _ hrinit ih hrstep

/-- DRILL 12 (`LTS.invariant_weaken`): Implication lifting for invariants.
    Hint: Zero induction. -/
theorem invariant_weaken {State : Type u} {Action : Type v}
    (M : LTS State Action) {P Q : State → Prop}
    (hP : M.IsInvariant P) (hImp : ∀ s, P s → Q s) :
    M.IsInvariant Q := by
  unfold IsInvariant
  intro s hr
  apply hImp
  · unfold IsInvariant at hP
    apply hP
    · assumption

/-- DRILL 13 (`LTS.invariant_and`): Conjunction of two invariants.
    Hint: Zero induction. -/
theorem invariant_and {State : Type u} {Action : Type v}
    (M : LTS State Action) {P Q : State → Prop}
    (hP : M.IsInvariant P) (hQ : M.IsInvariant Q) :
    M.IsInvariant (fun s => P s ∧ Q s) := by
  unfold IsInvariant at *
  intro s hr
  constructor
  · apply hP
    · exact hr
  · apply hQ
    · exact hr

/-- DRILL 14 (`LTS.invariant_of_closed`): Unstrengthened inductive invariance
    derived directly from `prove_invariant`. -/
theorem invariant_of_closed {State : Type u} {Action : Type v}
    (M : LTS State Action) (P : State → Prop)
    (hInit : ∀ s, M.init s → P s)
    (hClosed : ∀ s a s', P s → M.step s a s' → P s') :
    M.IsInvariant P := by
  unfold IsInvariant
  intro s h
  induction h with
  | init hinit => apply hInit _ hinit
  | step hr hstep ih =>
      apply hClosed
      · exact ih
      · exact hstep

/-- DRILL 15 (`LTS.reachable_of_star`): Cons-to-snoc accumulator bridge from
    `Star` traces into `Reachable`. -/
theorem reachable_of_star {State : Type u} {Action : Type v}
    (M : LTS State Action) {x y : State} {tr : List Action}
    (hRx : Reachable M x) (hTr : Star M.step x tr y) :
    Reachable M y := by
  induction hTr with
  | refl => assumption
  | head hstep hstar ih =>
      apply ih
      apply Reachable.step
      · exact hRx
      · exact hstep

/-- DRILL 16 (`LTS.reachable_iff_trace`): Equivalence between inductive
    `Reachable` and existence of a finite `Star` trace from an initial state. -/
theorem reachable_iff_trace {State : Type u} {Action : Type v}
    (M : LTS State Action) (s : State) :
    Reachable M s ↔ ∃ s₀ tr, M.init s₀ ∧ Star M.step s₀ tr s := by
  constructor
  · intro hr
    induction hr with
    | init hinit =>
      refine ⟨_, [], hinit, ?_⟩
      exact Star.refl _
    | step hreachable hstep ih =>
      rename_i a
      rcases ih with ⟨s0, tr1, hinit, hstar⟩
      refine ⟨s0, tr1 ++ [a], hinit, ?_⟩
      apply Star.snoc
      · exact hstar
      · exact hstep
  · intro ⟨s0, tr, hinit, hstar⟩
    apply reachable_of_star (x := s0)
    · apply Reachable.init
      · exact hinit
    · exact hstar

end LTS

-- ============================================================================
-- PART 3: TRAP ALGEBRA & METASTABLE META-THEORY (DRILLS 17 – 23)
-- ============================================================================

/-- `Trap` is closed (absorbing) under transition relation `step`. -/
def IsClosedTrap {State : Type u} {Action : Type v}
    (step : State → Action → State → Prop) (Trap : State → Prop) : Prop :=
  ∀ s a s', Trap s → step s a s' → Trap s'

/-- Every state in `Trap` has at least one enabled transition (active livelock, not deadlock). -/
def IsLiveTrap {State : Type u} {Action : Type v}
    (step : State → Action → State → Prop) (Trap : State → Prop) : Prop :=
  ∀ s, Trap s → ∃ a s', step s a s'

/-- DRILL 17 (`IsClosedTrap.inter`): The intersection of two closed traps is closed. -/
theorem IsClosedTrap.inter {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop} {T₁ T₂ : State → Prop}
    (h₁ : IsClosedTrap step T₁) (h₂ : IsClosedTrap step T₂) :
    IsClosedTrap step (fun s => T₁ s ∧ T₂ s) := by
  unfold IsClosedTrap at *
  intro s a s' h1 h2
  constructor
  · apply h₁ (s := s) (a := a) (s' := s')
    · exact h1.left
    · assumption
  · apply h₂ (s := s) (a := a) (s' := s')
    · exact h1.right
    · assumption


/-- DRILL 18 (`IsClosedTrap.union`): The union of two closed traps is closed. -/
theorem IsClosedTrap.union {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop} {T₁ T₂ : State → Prop}
    (h₁ : IsClosedTrap step T₁) (h₂ : IsClosedTrap step T₂) :
    IsClosedTrap step (fun s => T₁ s ∨ T₂ s) := by
  unfold IsClosedTrap at *
  intro s a s' h1 h2
  rcases h1 with h1l | h1r
  · left
    exact h₁ _ _ _ h1l h2
  · right
    exact h₂ _ _ _ h1r h2

/-- DRILL 19 (`IsClosedTrap.of_sub_step`): Contravariance in `step`.
    Removing transitions (moving to a sub-relation `step₁ ⊆ step₂`) cannot
    break a closed trap's walls. -/
theorem IsClosedTrap.of_sub_step {State : Type u} {Action : Type v}
    {step₁ step₂ : State → Action → State → Prop} {Trap : State → Prop}
    (hSub : ∀ s a s', step₁ s a s' → step₂ s a s')
    (hClosed : IsClosedTrap step₂ Trap) :
    IsClosedTrap step₁ Trap := by
  unfold IsClosedTrap at *
  intro s a s' htrap hstep
  refine hClosed s a s' htrap ?_
  exact hSub _ _ _ hstep

/-- DRILL 20 (`IsLiveTrap.mono_step`): Covariance in `step`.
    Adding transitions (moving to a super-relation `step₁ ⊆ step₂`) preserves
    trap liveness. -/
theorem IsLiveTrap.mono_step {State : Type u} {Action : Type v}
    {step₁ step₂ : State → Action → State → Prop} {Trap : State → Prop}
    (hSub : ∀ s a s', step₁ s a s' → step₂ s a s')
    (hLive : IsLiveTrap step₁ Trap) :
    IsLiveTrap step₂ Trap := by
  unfold IsLiveTrap at *
  intro s htrap
  have ⟨a, s', hstep⟩ := hLive _ htrap
  exact ⟨_, _, hSub s a s' hstep⟩

/-- DRILL 21 (`IsLiveTrap.union`): The union of two live traps is live. -/
theorem IsLiveTrap.union {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop} {T₁ T₂ : State → Prop}
    (h₁ : IsLiveTrap step T₁) (h₂ : IsLiveTrap step T₂) :
    IsLiveTrap step (fun s => T₁ s ∨ T₂ s) := by
  unfold IsLiveTrap at *
  intro s
  rintro (h1 | h2)
  · exact h₁ _ h1
  · exact h₂ _ h2

/-- DRILL 22 (`metastable_persistence`):
    Suppose a trace under `fullStep` drives an initial state `s₀` into `s_trap`
    satisfying `Trap s_trap`, where `Trap` is closed under `faultFreeStep`.
    Then every subsequent fault-free continuation remains in `Trap` forever. -/
theorem metastable_persistence {State : Type u} {Action : Type v}
    {fullStep faultFreeStep : State → Action → State → Prop}
    {Trap : State → Prop}
    (hClosed : IsClosedTrap faultFreeStep Trap)
    {s₀ s_trap s_final : State} {triggerTrace postTrace : List Action}
    (_hTrigger : Star fullStep s₀ triggerTrace s_trap)
    (hEntered : Trap s_trap)
    (hPost : Star faultFreeStep s_trap postTrace s_final) :
    Trap s_final := by
  apply Star.preserve (hClosed := hClosed)
  · exact hEntered
  · exact hPost

/-- DRILL 23 (`live_trap_arbitrary_horizon`):
    If `Trap` is both closed and live under `step`, then from any trapped
    state `s`, for every horizon length `n : Nat`, there exists a trace of
    exact length `n` whose endpoint remains trapped. -/
theorem live_trap_arbitrary_horizon {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop} {Trap : State → Prop}
    (hClosed : IsClosedTrap step Trap)
    (hLive : IsLiveTrap step Trap)
    {s : State} (hTrap : Trap s) :
    ∀ n : Nat, ∃ (tr : List Action) (s' : State),
      tr.length = n ∧ Star step s tr s' ∧ Trap s' := by
  unfold IsClosedTrap at *
  unfold IsLiveTrap at *
  intro n
  induction n with
  | zero      => exact ⟨[], s, by simp only [List.length_nil], Star.refl s, hTrap⟩
  | succ n ih =>
    rcases ih with ⟨tr, s', htr, hstar, htrap⟩
    have ⟨a, s'', hsteps''⟩ := hLive s' htrap
    refine ⟨tr ++ [a], s'', ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, htr]
    · apply Star.snoc (s₁ := s) (s₂ := s') (s₃ := s'')
      · assumption
      · assumption
    · apply hClosed (s := s') (a := a) (s' := s'')
      · assumption
      · exact hsteps''

-- ============================================================================
-- PART 4: LYAPUNOV POTENTIAL & STORM-DRAIN META-THEORY (DRILLS 24 – 25)
-- ============================================================================

/-- DRILL 24 (`potential_drop_along_trace`):
    Classify actions into progress actions (which strictly decrease `Φ`) vs
    background actions (which do not increase `Φ`). -/
theorem potential_drop_along_trace {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop}
    (Φ : State → Nat) (isProgress : Action → Bool)
    (hNonInc : ∀ s a s', step s a s' → Φ s' ≤ Φ s)
    (hDec : ∀ s a s', isProgress a = true → step s a s' → Φ s' + 1 ≤ Φ s)
    {s₁ s₂ : State} {tr : List Action}
    (hTrace : Star step s₁ tr s₂) :
    Φ s₂ + (tr.filter isProgress).length ≤ Φ s₁ := by
  induction hTrace with
  | refl =>
    simp only [List.filter_nil, List.length_nil, Nat.add_zero, Std.le_refl]
  | @head s1 s2 s3 a tr' hstep hstar ih =>
    simp only [List.filter_cons]
    have _ := hNonInc s1 a s2 hstep
    split
    · simp only [List.length_cons]
      have _ := hDec s1 a s2 (by assumption) hstep
      omega
    · omega

/-- DRILL 25 (`complete_drain_at_potential_count`):
    Once a trace executes `Φ s₁` progress actions, the potential `Φ s₂`
    is forced to equal `0` (complete recovery). -/
theorem complete_drain_at_potential_count {State : Type u} {Action : Type v}
    {step : State → Action → State → Prop}
    (Φ : State → Nat) (isProgress : Action → Bool)
    (hNonInc : ∀ s a s', step s a s' → Φ s' ≤ Φ s)
    (hDec : ∀ s a s', isProgress a = true → step s a s' → Φ s' + 1 ≤ Φ s)
    {s₁ s₂ : State} {tr : List Action}
    (hTrace : Star step s₁ tr s₂)
    (hCount : Φ s₁ ≤ (tr.filter isProgress).length) :
    Φ s₂ = 0 := by
  induction hTrace with
  | refl =>
    simp only [List.filter_nil, List.length_nil, Nat.le_zero_eq] at hCount
    assumption
  | @head s1 s2 s3 a' tr' hstep hstar ih =>
    apply ih
    simp [List.filter_cons] at hCount
    have _ := hNonInc s1 a' s2 (by assumption)
    split at hCount
    · have _ := hDec s1 a' s2 (by assumption) (by assumption)
      simp only [List.length_cons] at hCount
      omega
    · omega

-- ============================================================================
-- PART 5: FORWARD SIMULATION ALGEBRA & LIFTING (DRILLS 26 – 28)
-- ============================================================================

/-- A forward simulation from concrete machine `M₁` to abstract machine `M₂`. -/
structure ForwardSimulation {S₁ : Type u₁} {S₂ : Type u₂} {Action : Type v}
    (M₁ : LTS S₁ Action) (M₂ : LTS S₂ Action) (R : S₁ → S₂ → Prop) : Prop where
  init_sim : ∀ s₁, M₁.init s₁ → ∃ s₂, M₂.init s₂ ∧ R s₁ s₂
  step_sim : ∀ s₁ s₂ a s₁', R s₁ s₂ → M₁.step s₁ a s₁' →
    ∃ s₂', M₂.step s₂ a s₂' ∧ R s₁' s₂'

/-- DRILL 26 (`ForwardSimulation.id`): Reflexivity—every LTS forward-simulates
    itself via equality. -/
theorem ForwardSimulation.id {S : Type u} {Action : Type v}
    (M : LTS S Action) :
    ForwardSimulation M M (fun s₁ s₂ => s₁ = s₂) := by
      constructor
      · intro s1 hinit
        exact ⟨s1, hinit, rfl⟩
      · intro s1 s2 a s1' heq hstep
        rw [heq] at hstep
        refine ⟨s1', hstep, rfl⟩

/-- DRILL 27 (`ForwardSimulation.comp`): Transitivity—forward simulations
    compose along relational composition. -/
theorem ForwardSimulation.comp {S₁ : Type u₁} {S₂ : Type u₂} {S₃ : Type u₃} {Action : Type v}
    {M₁ : LTS S₁ Action} {M₂ : LTS S₂ Action} {M₃ : LTS S₃ Action}
    {R₁₂ : S₁ → S₂ → Prop} {R₂₃ : S₂ → S₃ → Prop}
    (sim₁₂ : ForwardSimulation M₁ M₂ R₁₂)
    (sim₂₃ : ForwardSimulation M₂ M₃ R₂₃) :
    ForwardSimulation M₁ M₃ (fun s₁ s₃ => ∃ s₂, R₁₂ s₁ s₂ ∧ R₂₃ s₂ s₃) := by
  constructor
  · intro s1 hinit
    rcases sim₁₂ with ⟨siminit₁₂, simstep₁₂⟩
    rcases sim₂₃ with ⟨siminit₂₃, simstep₂₃⟩
    have ⟨s₂, h3, h4⟩  := siminit₁₂ _ hinit
    have ⟨s₃, h5, h6⟩  := siminit₂₃  _ h3
    refine ⟨s₃, h5, ?_⟩
    exact ⟨s₂, h4, h6⟩
  · intro s1 s2 a s1' ⟨s₁, h1, h2⟩ hstep
    rcases sim₁₂ with ⟨siminit₁₂, simstep₁₂⟩
    rcases sim₂₃ with ⟨siminit₂₃, simstep₂₃⟩
    have ⟨s₂, h3, h4⟩ := simstep₁₂ s1 _ _ s1' h1 hstep
    have ⟨s₃, h5, h6⟩ := simstep₂₃ _ _ _ _ h2 h3
    refine ⟨_, h5, ?_⟩
    exact ⟨_, h4, h6⟩

/-- DRILL 28 (`ForwardSimulation.lift_invariant`):
    Forward simulation lifts abstract invariants down to the concrete machine. -/
theorem ForwardSimulation.lift_invariant {S₁ : Type u₁} {S₂ : Type u₂} {Action : Type v}
    {M₁ : LTS S₁ Action} {M₂ : LTS S₂ Action} {R : S₁ → S₂ → Prop}
    (sim : ForwardSimulation M₁ M₂ R)
    {P₂ : S₂ → Prop} {P₁ : S₁ → Prop}
    (hInv₂ : M₂.IsInvariant P₂)
    (hRel : ∀ s₁ s₂, R s₁ s₂ → P₂ s₂ → P₁ s₁) :
    M₁.IsInvariant P₁ := by
      unfold LTS.IsInvariant at *
      have interm: ∀ s₁, Reachable M₁ s₁ → ∃ s₂, Reachable M₂ s₂ ∧ R s₁ s₂ := by
        intro s₁ hr
        rcases sim with ⟨sim_init, sim_step⟩
        induction hr with
        | @init s1 sinit =>
          have ⟨s2, hr, hrs1s2⟩ := (sim_init s1 sinit)
          refine ⟨s2, ?_, ?_⟩
          · apply Reachable.init
            · assumption
          · assumption
        | @step s s' a hr' hstep ih =>
          rcases ih with ⟨s2, hr, rss2⟩
          have ⟨s2', hstep', hrss2⟩ := sim_step s s2 _ _ rss2 hstep
          refine ⟨s2', ?_, ?_⟩
          · apply Reachable.step
            · exact hr
            · exact hstep'
          · assumption

      intro s1 hr
      have ⟨s2, hreach2, hrs1s2⟩ := interm s1 hr
      apply hRel (s₁ := s1) (s₂ := s2)
      · assumption
      · apply hInv₂ _ hreach2

end Foundations
end MetastableByDesign
