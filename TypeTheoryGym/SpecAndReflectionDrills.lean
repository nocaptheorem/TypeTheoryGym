set_option linter.unusedVariables false

namespace SpecAndReflectionDrills

universe u v w

-- ============================================================================
-- 0. ORIENTATION: TACTICAL SPECIFICATION, REFLECTION & PROTOCOL VERIFICATION
-- ============================================================================
-- Guiding Creed: "Implementation is cheap; specification is priceless."
--
-- 126 exercises across 9 progressive Parts (Parts 3–11):
--   - Part 3  (3.1 – 3.16)  : Tactical Surgery (`rw`, `have`, `suffices`, `injection`, `generalizing`)
--   - Part 4  (4.1 – 4.16)  : Universal, Existential & Unique Quantification (`∀`, `∃`, `∃!`, `TrUnique`)
--   - Part 5  (5.1 – 5.14)  : The `Prop` vs `Type` Firewall, `Subtype` & Bounded Witness Search
--   - Part 6  (6.1 – 6.16)  : Boolean Reflection, `Decidable`, `dite`, `split` & `List.all`/`any`
--   - Part 7  (7.1 – 7.14)  : Partial Evaluators (`Option`, `Except`) & Multi-Step `execTrace`
--   - Part 8  (8.1 – 8.12)  : Classical Logic & Noncomputable Scheduler Choice (`Classical.choose`)
--   - Part 9  (9.1 – 9.14)  : Extensionality, `Nat` Underflow Bugs & `Cslib` `@[grind]` Automation
--   - Part 10 (10.1 – 10.12): Capstone I  — Reflected Quorum & Packet Admission Controller
--   - Part 11 (11.1 – 11.12): Capstone II — Epistemic Clock-Skew Audit & Storage Epoch Fencing
-- ============================================================================


-- ============================================================================
-- PART 3: TACTICAL SURGERY (`rw`, `have`, `suffices`, `injection`, `generalizing`) (3.1 – 3.16)
-- ============================================================================
-- Goal: Upgrade manual eliminator moves into effortless tactic fluency
-- so you NEVER get stuck on proof plumbing in `Cslib` or `MetastableByDesign`!
--   - `rw [h]` / `rw [← h]` / `rw [h] at h2` / `rwa`  (replaces `eqSubst`)
--   - `have` (forward lemma) & `suffices` (backward reduction)
--   - `injection` & `subst` & `nomatch` (replaces manual discrimination tricks)
--   - `cases hEq : expr` (case-splits `expr` while keeping `hEq : expr = ...`!)
--   - `induction ... generalizing ...` (replaces manual `M := fun xs => ∀ acc, ...`!)

inductive ReplicaMsg : Type where
  | heartbeat (epoch : Nat) : ReplicaMsg
  | append    (epoch seq payload : Nat) : ReplicaMsg
  deriving DecidableEq, Repr

def msgEpoch : ReplicaMsg → Nat
  | ReplicaMsg.heartbeat e  => e
  | ReplicaMsg.append e _ _ => e

def filterByEpoch (targetEpoch : Nat) : List ReplicaMsg → List ReplicaMsg
  | [] => []
  | m :: ms =>
    if msgEpoch m == targetEpoch then
      m :: filterByEpoch targetEpoch ms
    else
      filterByEpoch targetEpoch ms

def addTail : Nat → Nat → Nat
  | 0,     acc => acc
  | n + 1, acc => addTail n (acc + 1)

def revTail {α : Type} : List α → List α → List α
  | [],      acc => acc
  | x :: xs, acc => revTail xs (x :: acc)

/-- EXERCISE 3.1: Forward & reverse `rw` chain (`rw_chain_bridge`).
Solve in 1–2 lines with `rw [h1, ← h2, h3]`! -/
theorem rw_chain_bridge {α β : Type} (f : α → β) {a b c d : α}
    (h1 : a = b) (h2 : c = b) (h3 : c = d) : f a = f d := by
  rw [h1]
  rw [←h2]
  rw [h3]

/-- EXERCISE 3.2: Rewriting inside a hypothesis with `rw [...] at ...` and `rwa` (`rw_at_hyp_drill`). `rwa [hEq] at hP` rewrites `hP` and immediately closes the goal by assumption! -/
theorem rw_at_hyp_drill {α : Type} (P : α → Prop) {x y z : α}
    (hxy : x = y) (hzy : z = y) (hPx : P x) : P z := by
  rw [hzy]
  rwa [hxy] at hPx

/-- EXERCISE 3.3: Backward goal reduction with `suffices` (`suffices_drill`).
`Cslib` uses `suffices H : Mid by ...` constantly to state a cleaner intermediate claim,
close the main goal from `H` in 1 line, and then prove `Mid`! -/
theorem suffices_drill (f : Nat → Nat) (x y : Nat)
    (hMono : ∀ a b, a ≤ b → f a ≤ f b)
    (hStep : x + 2 ≤ y) : f x ≤ f y := by
  exact hMono _ _ (by omega: x ≤ y)

/-- EXERCISE 3.4: Constructor disjointness via `nomatch` (`msg_disjoint_heartbeat_append`).
`nomatch h` (or `cases h`) kills impossible constructor equalities in 1 word! -/
theorem msg_disjoint_heartbeat_append {e1 e2 s p : Nat}
    (h : ReplicaMsg.heartbeat e1 = ReplicaMsg.append e2 s p) : False := by
  nomatch h

/-- EXERCISE 3.5: Multi-field constructor injectivity via `injection` (`msg_append_inj`).
`injection h with he hs hp` extracts ALL field equalities of `ReplicaMsg.append` at once! -/
theorem msg_append_inj {e1 e2 s1 s2 p1 p2 : Nat}
    (h : ReplicaMsg.append e1 s1 p1 = ReplicaMsg.append e2 s2 p2) :
    e1 = e2 ∧ s1 = s2 ∧ p1 = p2 := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- EXERCISE 3.6: Context cleanup via `subst` (`subst_cleanup_drill`).
When `heq : x = expr` has a free variable `x` on one side, `subst heq` substitutes `x`
everywhere in the context and goal and deletes `x` cleanly! -/
theorem subst_cleanup_drill (P : Nat → Nat → Prop) {a b c : Nat}
    (ha : a = b + 1) (hc : b + 1 = c) (hP : P a a) : P c (b + 1) := by
  rw [← hc]
  rwa [ha] at hP

/-- EXERCISE 3.7: Congruence tactic `congr` on composite structures (`congr_pair_list`).
`congr 1` peels off matching outer constructors (`Prod.mk`, `List.cons`, `some`, etc.)
and leaves ONLY the differing subterms as subgoals! -/
theorem congr_pair_list {α : Type} (x y : α) (xs ys : List α) (k m : Nat)
    (hxy : x = y) (hxs : xs = ys) (hkm : 0 + k = m) :
    (x :: xs, k) = (y :: ys, m) := by
  simp only [Prod.mk.injEq, List.cons.injEq]
  exact ⟨⟨hxy, hxs⟩, by grind only⟩

/-- EXERCISE 3.8: Equation-retaining case split `cases hEq : expr` (`cases_eq_retain_drill`).
CRITICAL PROTOCOL PATTERN: Suppose `g : Nat → Option Nat` is an opaque/complex step function
and you know `h : match g x with | some v => v > 0 | none => False`.
If you run plain `cases g x`, Lean forgets the link unless `g x` is rewritten everywhere;
`cases hEq : g x with | none => ... | some v => ...` both splits AND gives you `hEq : g x = some v`! -/
theorem cases_eq_retain_drill (g : Nat → Option Nat) (x : Nat)
    (hOk : match g x with | some v => 0 < v | none => False) :
    ∃ v, g x = some v ∧ 0 < v := by
  split at hOk
  · exact ⟨_, by assumption, hOk⟩
  · contradiction

def sumFirstN : Nat → Nat
  | 0     => 0
  | n + 1 => sumFirstN n + (n + 1)

/-- EXERCISE 3.9: Structural `induction` on `Nat` (`sumFirstN_twice`).
Prove `2 * sumFirstN n = n * (n + 1)` using
`induction n with | zero => ... | succ k ih => ...`! -/
theorem sumFirstN_twice (n : Nat) : 2 * sumFirstN n = n * (n + 1) := by
  induction n with
  | zero      => rfl
  | succ n ih =>
    unfold sumFirstN
    have h : 2 * (sumFirstN n  + (n + 1)) =
             2 * (sumFirstN n) + 2 * (n + 1) := by simp +arith only
    rw [h, ih]
    grind only

/-- EXERCISE 3.10: Accumulator induction via `induction n generalizing acc` (`addTail_eq_add`)!
In tactic mode, `induction n generalizing acc` builds the `∀ acc` accumulator motive for you! -/
theorem addTail_eq_add (n acc : Nat) : addTail n acc = acc + n := by
  induction n generalizing acc with
  | zero      =>
      unfold addTail
      rfl
  | succ n ih =>
      unfold addTail
      have ih' := ih (acc + 1)
      rw [ih']
      grind only

/-- EXERCISE 3.11: List accumulator reversal via `induction xs generalizing acc` (`revTail_eq_reverse_append`)!
Watch how `induction xs generalizing acc` + `simp` closes it in 5 lines! -/
theorem revTail_eq_reverse_append {α : Type} (xs acc : List α) :
  revTail xs acc = xs.reverse ++ acc := by
    induction xs generalizing acc with
    | nil          => rfl
    | cons x xs ih =>
        have ih' := ih (acc.cons x)
        unfold revTail
        rw [ih']
        simp only [List.reverse_cons,
                   List.append_assoc,
                   List.cons_append,
                   List.nil_append]

/-- EXERCISE 3.12: `List.foldl` shift law via `generalizing` (`foldl_add_shift`).
Prove `xs.foldl (fun acc x => acc + x) init = init + xs.foldl (fun acc x => acc + x) 0`
by `induction xs generalizing init`! -/
theorem foldl_add_shift (xs : List Nat) (init : Nat) :
  xs.foldl (fun acc x => acc + x) init =
  init + xs.foldl (fun acc x => acc + x) 0 := by
    induction xs generalizing init with
    | nil          => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      have ih' := ih (init + x)
      rw [ih']
      grind only

/-- EXERCISE 3.13: Filtering messages never increases log length (`filterByEpoch_length_le`).
Hint: `induction ms`, unfold `filterByEpoch`, `split` on the `if`, and use `omega`! -/
theorem filterByEpoch_length_le (e : Nat) (ms : List ReplicaMsg) :
  (filterByEpoch e ms).length ≤ ms.length := by
    induction ms with
    | nil          =>
      simp only [List.length_nil, Nat.le_zero_eq, List.length_eq_zero_iff]
      rfl
    | cons x xs ih =>
      simp only [filterByEpoch]
      split
      · simp only [List.length_cons, Nat.add_le_add_iff_right]
        assumption
      · simp only [List.length_cons]
        omega

/-- EXERCISE 3.14: Every message surviving `filterByEpoch e` has `msgEpoch m = e` (`filterByEpoch_mem_epoch`).
Hint: `induction ms`, unfold `filterByEpoch` at `hMem`, `split at hMem`, and unpack `List.mem_cons`! -/
theorem filterByEpoch_mem_epoch (e : Nat) (ms : List ReplicaMsg) (m : ReplicaMsg)
  (hMem : m ∈ filterByEpoch e ms) : msgEpoch m = e := by
    induction ms with
    | nil          => contradiction
    | cons x xs ih =>
      simp only [filterByEpoch] at hMem
      split at hMem
      · rename_i h
        simp only [beq_iff_eq] at h
        have h3: m = x ∨ m ∈ filterByEpoch e xs := by grind only [= List.mem_cons]
        rcases h3 with h31 | h32
        · rwa [h31]
        · exact ih h32
      · exact ih hMem

/-- EXERCISE 3.15: `filterByEpoch` distributes over `++` (`filterByEpoch_append`). -/
theorem filterByEpoch_append (e : Nat) (ms₁ ms₂ : List ReplicaMsg) :
  filterByEpoch e (ms₁ ++ ms₂) = filterByEpoch e ms₁ ++ filterByEpoch e ms₂ := by
    induction ms₁ with
    | nil          => rfl
    | cons x xs ih =>
      simp [filterByEpoch];
      split
      · simp only [List.cons_append, List.cons.injEq, true_and]
        exact ih
      · exact ih

/-- EXERCISE 3.16: `filterByEpoch` is idempotent (`filterByEpoch_idem`).
Filtering an already-filtered epoch stream a second time is a no-op! -/
theorem filterByEpoch_idem (e : Nat) (ms : List ReplicaMsg) :
  filterByEpoch e (filterByEpoch e ms) = filterByEpoch e ms := by
    induction ms with
    | nil => rfl
    | cons x xs ih =>
      by_cases h: msgEpoch x == e
      · simp only [filterByEpoch, h, ↓reduceIte, List.cons.injEq, true_and]
        exact ih
      · simp only [filterByEpoch, h, Bool.false_eq_true, ↓reduceIte]
        exact ih

-- ============================================================================
-- PART 4: UNIVERSAL, EXISTENTIAL & UNIQUE QUANTIFICATION (`∀`, `∃`, `∃!`, `TrUnique`) (4.1 – 4.16)
-- ============================================================================
-- Goal: Master `∀`, `∃`, bounded quantifiers, unique existence `∃!`, and
-- `Cslib`'s `TrUnique` characterization of deterministic protocol steps
-- (see `Cslib/Algorithms/StatefulProcesses/DiffieHellman/Basic.lean`!).

def ExistsUnique {α : Sort u} (P : α → Prop) : Prop :=
  ∃ x, P x ∧ ∀ y, P y → y = x

syntax "∃! " ident (" : " term)? ", " term : term
macro_rules
  | `(∃! $x:ident : $t, $p) => `(ExistsUnique (fun ($x : $t) => $p))
  | `(∃! $x:ident, $p)      => `(ExistsUnique (fun $x => $p))

def Deterministic {State Act : Type} (step : State → Act → State → Prop) : Prop :=
  ∀ s a s₁ s₂, step s a s₁ → step s a s₂ → s₁ = s₂

def Enabled {State Act : Type} (step : State → Act → State → Prop) (s : State) (a : Act) : Prop :=
  ∃ s', step s a s'

/-- `Cslib.LTS.TrUnique` pattern (from `DiffieHellman/Basic.lean`): state `s` has
    a single forced outgoing label `a` AND a single forced target state `s'`. -/
def TrUnique {State Act : Type} (step : State → Act → State → Prop)
    (s : State) (a : Act) (s' : State) : Prop :=
  step s a s' ∧ ∀ a'' s'', step s a'' s'' → a'' = a ∧ s'' = s'

/-- EXERCISE 4.1: Functoriality / monotonicity of `Exists` (`exists_map`). -/
theorem exists_map {α : Type} {P Q : α → Prop}
    (himp : ∀ x, P x → Q x) (hex : ∃ x, P x) : ∃ x, Q x := by
  rcases hex with ⟨x, hpx⟩
  refine ⟨x, ?_⟩
  apply himp
  · assumption

/-- EXERCISE 4.2: Universal quantification distributes over conjunction (`forall_and_distrib`). -/
theorem forall_and_distrib {α : Type} {P Q : α → Prop} :
  (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ (∀ x, Q x) := by
    constructor
    · intro h
      constructor
      · intro x
        exact (h x).left
      · intro x
        exact (h x).right
    · intro ⟨h1, h2⟩ x
      exact ⟨h1 x, h2 x⟩

/-- EXERCISE 4.3: Disjunction of universals implies universal disjunction (`forall_or_imp`). -/
theorem forall_or_imp {α : Type} {P Q : α → Prop} :
  (∀ x, P x) ∨ (∀ x, Q x) → ∀ x, P x ∨ Q x := by
    rintro (h1 | h2)
    · intro x
      left
      exact h1 x
    · intro x
      right
      exact h2 x

/-- EXERCISE 4.4: Existential quantification distributes over disjunction (`exists_or_distrib`). -/
theorem exists_or_distrib {α : Type} {P Q : α → Prop} :
  (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) := by
    constructor
    · intro ⟨x, hor⟩
      rcases hor with h1 | h2
      · left
        exact ⟨x, h1⟩
      · right
        exact ⟨x, h2⟩
    · rintro (⟨x, h1⟩  | ⟨x, h2⟩)
      · refine ⟨x, ?_⟩
        left
        assumption
      · refine ⟨x, ?_⟩
        right
        assumption

/-- EXERCISE 4.5: Pulling a constant proposition out of `∃` (`exists_and_const_right`).
Prove `(∃ x, P x ∧ R) ↔ (∃ x, P x) ∧ R` (needs NO inhabited assumption on `α`!). -/
theorem exists_and_const_right {α : Type} {P : α → Prop} {R : Prop} :
  (∃ x, P x ∧ R) ↔ (∃ x, P x) ∧ R := by
    constructor
    · intro ⟨x, hpx, r⟩
      exact ⟨⟨x, hpx⟩, r⟩
    · intro ⟨⟨x, hpx⟩ , r⟩
      exact ⟨x, hpx, r⟩

/-- EXERCISE 4.6: Currying an existential premise (`exists_imp_iff_forall`). -/
theorem exists_imp_iff_forall {α : Type} {P : α → Prop} {R : Prop} :
  ((∃ x, P x) → R) ↔ (∀ x, P x → R) := by
    constructor
    · intro h x hpx
      apply h
      · exact ⟨x, hpx⟩
    · intro h ⟨x, hpx⟩
      exact h x hpx

/-- EXERCISE 4.7: Swapping like quantifiers (`forall_swap_exists_swap`). -/
theorem forall_swap_exists_swap {α β : Type} {R : α → β → Prop} :
    ((∀ x y, R x y) ↔ (∀ y x, R x y)) ∧
    ((∃ x y, R x y) ↔ (∃ y x, R x y)) := by
  constructor
  · constructor
    · intro h y x
      exact h x y
    · intro h x y
      exact h y x
  · constructor
    · intro ⟨x, y, h⟩
      exact ⟨y, x, h⟩
    · intro ⟨y, x, h⟩
      exact ⟨x, y, h⟩

/-- EXERCISE 4.8: Uniform witness vs dependent witness (`exists_forall_imp_forall_exists`). -/
theorem exists_forall_imp_forall_exists {α β : Type} {R : α → β → Prop} :
    (∃ x, ∀ y, R x y) → (∀ y, ∃ x, R x y) := by
  intro ⟨x, h⟩ y
  refine ⟨x, ?_⟩
  apply h

/-- EXERCISE 4.9: Constructive existential negation (`not_exists_iff_forall_not`) &
bounded existential negation (`not_bounded_exists_iff`). -/
theorem not_bounded_exists_iff {α : Type} {K P : α → Prop} :
  ((¬∃ x, P x) ↔ (∀ x, ¬P x)) ∧
  ((¬∃ x, K x ∧ P x) ↔ (∀ x, K x → ¬P x)) := by
    constructor
    · constructor
      · intro h x hpx
        simp only [not_exists] at h
        apply h
        · exact hpx
      · intro h1 ⟨x, hpx⟩
        apply h1
        · exact hpx
    · constructor
      · intro h1 x h3 h4
        apply h1
        · refine ⟨x, ?_, ?_⟩
          · assumption
          · assumption
      · intro h1 ⟨x, h2⟩
        apply h1
        · exact h2.left
        · exact h2.right

/-- EXERCISE 4.10: One-point elimination laws (`forall_eq_and_exists_eq`).
Used constantly after `injection` or `subst` in transition proofs:
`(∀ x, x = a → P x) ↔ P a` and `(∃ x, x = a ∧ P x) ↔ P a`! -/
theorem forall_eq_and_exists_eq {α : Type} (a : α) (P : α → Prop) :
  ((∀ x, x = a → P x) ↔ P a) ∧ ((∃ x, x = a ∧ P x) ↔ P a) := by
    constructor
    · constructor
      · intro h
        exact h a (rfl)
      · intro h1 x h2
        rwa [h2]
    · constructor
      · intro ⟨x, h1, h2⟩
        rwa [h1] at h2
      · intro h
        exact ⟨a, rfl, h⟩

/-- EXERCISE 4.11: Factoring `∃!` into Existence + Pairwise Uniqueness (`existsUnique_of_exists_of_unique`). -/
theorem existsUnique_of_exists_of_unique {α : Type} {P : α → Prop}
  (hex : ∃ x, P x) (huniq : ∀ x y, P x → P y → x = y) : ∃! x, P x := by
    unfold ExistsUnique
    rcases hex with ⟨x, hpx⟩
    refine ⟨x, ?_⟩
    constructor
    · dsimp only
      assumption
    · dsimp only
      intro y h2
      refine huniq y x ?_  ?_ <;> assumption

/-- EXERCISE 4.12: Extracting existence & pairwise uniqueness from `∃!` (`existsUnique_elim_laws`). -/
theorem existsUnique_elim_laws {α : Type} {P : α → Prop} (h : ∃! x, P x) :
  (∃ x, P x) ∧ (∀ y z, P y → P z → y = z) := by
    unfold ExistsUnique at h
    rcases h with ⟨x, h1, h2⟩
    constructor
    · exact ⟨x, by assumption⟩
    · intro y z h3 h4
      have h5 := h2 y (by assumption)
      have h6 := h2 z (by assumption)
      rw [h5]
      exact Eq.symm h6

/-- EXERCISE 4.13: Equivalence congruence of `∃!` (`existsUnique_congr`). -/
theorem existsUnique_congr {α : Type} {P Q : α → Prop}
  (heq : ∀ x, P x ↔ Q x) : (∃! x, P x) ↔ (∃! x, Q x) := by
    unfold ExistsUnique at *
    constructor
    · intro ⟨x, h1, h2⟩
      dsimp only at h1
      refine ⟨x, ?_⟩
      dsimp only
      constructor
      · exact (heq x).mp h1
      · intro y qy
        apply h2
        · apply (heq y).mpr
          · assumption
    · intro ⟨x, h1, h2⟩
      refine ⟨x, ?_⟩
      dsimp only at *
      constructor
      · apply (heq x).mpr
        · assumption
      · intro y hpy
        apply h2
        · apply (heq y).mp
          · assumption

/-- EXERCISE 4.14: Unique next-state characterization (`step_existsUnique_iff`). -/
theorem step_existsUnique_iff {State Act : Type} (step : State → Act → State → Prop) :
  (∀ s a, ∃! s', step s a s') ↔
  ((∀ s a, Enabled step s a) ∧ Deterministic step) := by
    unfold ExistsUnique Enabled Deterministic
    constructor
    · intro h
      constructor
      · intro s a
        have ⟨s', hstep, h1⟩ := h s a
        refine ⟨s', ?_⟩
        dsimp only at hstep
        exact hstep
      · intro s a s₁ s₂ hstep1 hstep2
        dsimp only at h
        have ⟨s', hstep, h⟩  := h s a
        have h1 := h s₁ (by assumption)
        have h2 := h s₂ (by assumption)
        rw [h1, h2]
    · intro ⟨h1, h2⟩  s a
      dsimp only
      have ⟨s', hstep⟩ := h1 s a
      refine ⟨s', ?_⟩
      constructor
      · assumption
      · intro s'' h
        apply Eq.symm
        exact h2 s a s' s'' (by assumption) (by assumption)

/-- EXERCISE 4.15: `Cslib` `TrUnique` implies unique `(a, s')` pair (`trUnique_iff_existsUnique_pair`).
In deterministic protocol phases (like Diffie-Hellman send/recv in `Cslib.StatefulProcesses`),
`TrUnique step s a s'` forces EVERY transition from `s` to equal `(a, s')`! -/
theorem trUnique_imp_existsUnique_pair {State Act : Type}
  (step : State → Act → State → Prop) {s s' : State} {a : Act}
  (hU : TrUnique step s a s') :
  ∃! p : Act × State, step s p.1 p.2 := by
    unfold ExistsUnique
    unfold TrUnique at hU
    dsimp only
    rcases hU with ⟨h1, h2⟩
    refine ⟨(a, s'), h1, ?_⟩
    intro ⟨a', s''⟩ h3
    dsimp only at h3
    simp only [Prod.mk.injEq]
    exact h2 a' s'' h3

/-- EXERCISE 4.16: `TrUnique` inversion eliminator (`trUnique_invert_step`).
If `TrUnique step s a₁ s₁` holds, then ANY invariant/property `Q a₂ s₂` of an arbitrary
outgoing step `step s a₂ s₂` reduces immediately to `Q a₁ s₁`! -/
theorem trUnique_invert_step {State Act : Type}
  {step : State → Act → State → Prop} {s s₁ s₂ : State} {a₁ a₂ : Act}
  {Q : Act → State → Prop}
  (hU : TrUnique step s a₁ s₁) (hGoal : Q a₁ s₁)
  (hStep : step s a₂ s₂) : Q a₂ s₂ := by
    unfold TrUnique at hU
    suffices h: a₂  = a₁  ∧ s₂  = s₁  by
      rw [h.left, h.right]
      assumption
    rcases hU with ⟨hstep1, h⟩
    exact h a₂ s₂ (by assumption)

-- ============================================================================
-- SUPPLEMENTAL DRILLS (3.5a – 3.5e): `injection` vs `cases`
-- ============================================================================

/-- DRILL 3.5a (`injection` required — compound arithmetic inside constructor).
TRY `cases h` FIRST to see Lean reject it: `cases` tries to unify `e1 + 1` with
`e2 + 1` as free variables and fails.
USE `injection h with he hs _` to extract `he : e1 + 1 = e2 + 1` and `hs : s1 = s2`,
then close `e1 = e2` with `omega`. -/
theorem inj_compound_expr {e1 e2 s1 s2 p1 p2 : Nat}
  (h : ReplicaMsg.append (e1 + 1) s1 p1 = ReplicaMsg.append (e2 + 1) s2 p2) :
  e1 = e2 ∧ s1 = s2 := by
    injection h with hepoch_eq hseq_eq hpayload_eq
    refine ⟨?_, hseq_eq⟩
    clear hseq_eq hpayload_eq
    exact Nat.add_right_cancel hepoch_eq

/-- DRILL 3.5b (`injection` required — opaque function call inside constructor).
`cases h` cannot unify opaque terms `encode (msgEpoch m1)` and `encode (msgEpoch m2)`.
USE `injection h with hEnc` to peel off `Option.some` and hand `hEnc` directly to `hInj`. -/
theorem inj_opaque_fn (encode : Nat → Nat) (m1 m2 : ReplicaMsg)
  (h : Option.some (encode (msgEpoch m1)) = Option.some (encode (msgEpoch m2)))
  (hInj : ∀ a b, encode a = encode b → a = b) :
  msgEpoch m1 = msgEpoch m2 := by
    injection h with hval_eq
    exact hInj _ _ hval_eq

/-- DRILL 3.5c (`injection` chained — nested constructors with expressions).
Here `List.cons` wraps `ReplicaMsg.heartbeat (2 * e)`. `cases h` chokes on `2 * e1 = 2 * e2`.
USE `injection h with hHead hTail`, then run a second `injection hHead with hEpoch`
to peel the inner constructor layer, and finish with `omega`. -/
theorem inj_nested_layers {e1 e2 : Nat} {ms1 ms2 : List ReplicaMsg}
  (h : (ReplicaMsg.heartbeat (2 * e1) :: ms1) = (ReplicaMsg.heartbeat (2 * e2) :: ms2)) :
  e1 = e2 ∧ ms1 = ms2 := by
    injection h with head tail
    refine ⟨?_, tail⟩
    clear tail
    injection head with hhead_eq
    omega

/-- DRILL 3.5d (`cases` wins — all fields are free variables used across hypotheses).
`injection h with he hs hp` works here, but leaves you with 3 separate equalities to
rewrite or `subst` manually. Because all 6 arguments are bare variables,
USE `cases h` to extract AND substitute all three fields across `hValid` and the goal
in a single step. -/
theorem cases_multi_var_subst (Valid : Nat → Nat → Nat → Prop)
  {e1 e2 s1 s2 p1 p2 : Nat}
  (h : ReplicaMsg.append e1 s1 p1 = ReplicaMsg.append e2 s2 p2)
  (hValid : Valid e1 s1 p1) :
  Valid e2 s2 p2 := by
    cases h
    assumption

/-- DRILL 3.5e (`cases` or `injection` + `subst` — dependent transport).
Notice `idx : Fin n1` and `hP : P n1 idx` depend on `n1`.
1. Try `injection h with hn; rw [hn]`: `rw` FAILS (`motive is not type correct`).
2. Try `injection h with hn; subst hn`: SUCCEEDS, because `subst` transports dependent types.
3. Try `cases h` alone: SUCCEEDS in one line because `cases` on free-variable constructor
   equalities performs both `injection` and `subst` automatically. -/
theorem cases_dependent_fin {n1 n2 : Nat}
  (h : ReplicaMsg.heartbeat n1 = ReplicaMsg.heartbeat n2)
  (P : (n : Nat) → Fin n → Prop) (idx : Fin n1)
  (hP : P n1 idx) :
  ∃ idx' : Fin n2, P n2 idx' := by
    cases h
    exact ⟨idx, hP⟩

-- ============================================================================
-- SUPPLEMENTAL DRILLS (3.3a – 3.3e): BACKWARD REDUCTION WITH `suffices`
-- ============================================================================

/-- DRILL 3.3a (`suffices` over a monotonic wrapper).
Peel off `score` upfront with `suffices h : e1 ≤ e3 by exact hMono _ _ h`,
leaving a clean arithmetic goal for `omega`. -/
theorem suffices_epoch_chain (score : Nat → Nat) (e1 e2 e3 : Nat)
  (hMono : ∀ a b, a ≤ b → score a ≤ score b)
  (h1 : e1 + 3 ≤ e2) (h2 : e2 ≤ e3) :
  score e1 ≤ score e3 := by
    suffices h1 : e1 ≤ e2 by
      suffices h2 : e1 ≤ e3 by
        apply hMono
        · assumption
      omega
    omega

/-- DRILL 3.3b (`suffices` to reduce an opaque protocol predicate to arithmetic).
Instead of carrying `QuorumOk (acks + 1)` in your head, immediately reduce it via
`suffices h : total < 2 * (acks + 1) by exact hRule _ h`, then close with `omega`. -/
theorem suffices_quorum_majority (QuorumOk : Nat → Prop) (acks total : Nat)
  (hRule : ∀ k, total < 2 * k → QuorumOk k)
  (hHalf : total ≤ 2 * acks) :
  QuorumOk (acks + 1) := by
    apply hRule
    · omega

/-- DRILL 3.3c (`suffices` to strip a negation goal `¬ Stale msgE`).
When a rule already proves `¬ P` from a positive condition, `suffices` lets you
drop the negation immediately and stay in positive arithmetic. -/
theorem suffices_not_stale (Stale : Nat → Prop) (leaderEpoch msgE : Nat)
  (hFresh : ∀ e, leaderEpoch ≤ e → ¬ Stale e)
  (hDelta : leaderEpoch + 1 ≤ msgE) :
  ¬ Stale msgE := by
    apply hFresh
    · omega

/-- DRILL 3.3d (`suffices` to isolate the one differing constructor field).
Use `suffices he : e1 = e2 by rw [he]` to clear the `ReplicaMsg.append` wrapper
in one line, leaving just `e1 = e2` for `omega`. -/
theorem suffices_append_field {e1 e2 s p k : Nat}
  (hSum : e1 + k = e2 + k) :
  ReplicaMsg.append e1 s p = ReplicaMsg.append e2 s p := by
  suffices h : e1 = e2 by
    subst h
    rfl
  omega

/-- DRILL 3.3e (`suffices` in an LTS invariant proof).
Pattern you will use constantly in `MetastableByDesign`: reduce `Safe s2` to
`Inv s2` upfront (`suffices hInv2 : Inv s2 by exact hSafe s2 hInv2`), then walk
the invariant forward from `s0` to `s1` to `s2`. -/
theorem suffices_invariant_two_steps {State : Type}
  (step : State → State → Prop) (Inv Safe : State → Prop)
  {s0 s1 s2 : State}
  (hPres : ∀ a b, Inv a → step a b → Inv b)
  (hSafe : ∀ s, Inv s → Safe s)
  (hInv0 : Inv s0) (h01 : step s0 s1) (h12 : step s1 s2) :
  Safe s2 := by
    apply hSafe
    · suffices h: Inv s1 by
        exact hPres s1 s2 h h12
      exact hPres s0 s1 hInv0 h01


-- ============================================================================
-- SUPPLEMENTAL DRILLS (3.6a – 3.6e): CONTEXT CLEANUP WITH `subst`
-- ============================================================================

/-- DRILL 3.6a (Step-by-step `subst` chain — watch the InfoView shrink).
Notice `h3` has the free variable `d` on the RIGHT (`c + 1 = d`): `subst` handles
both directions automatically. Run `subst h1`, `subst h2`, `subst h3` one at a time
and watch `a`, `b`, and `d` disappear from context. -/
theorem subst_chain_cleanup (P : Nat → Nat → Prop) {a b c d : Nat}
    (h1 : a = b) (h2 : b = c + 1) (h3 : c + 1 = d)
    (hP : P a d) : P d (c + 1) := by
  subst h1 h2 h3
  assumption

/-- DRILL 3.6b (Batch elimination with `subst_vars`).
When context accumulates multiple variable equalities, `subst_vars` sweeps ALL of
them out in a single line—no need to name `he`, `hs`, or `hp`. -/
theorem subst_vars_batch (ValidLog : Nat → Nat → Nat → Nat → Prop)
    {e1 e2 s1 s2 p1 p2 k : Nat}
    (he : e1 = e2) (hs : s1 = s2 + k) (hp : p2 = p1)
    (hOk : ValidLog e1 s1 p1 k) :
    ValidLog e2 (s2 + k) p2 k := by
  subst_vars
  assumption

/-- DRILL 3.6c (`subst` unblocks definitional reduction).
After `subst hm`, `msgEpoch m` inside `hPos` becomes `msgEpoch (ReplicaMsg.append e s p)`,
which reduces definitionally to `e` (try `dsimp [msgEpoch] at hPos` to see it, or close
directly with `exact hPos`). -/
theorem subst_unblocks_def {m : ReplicaMsg} {e s p : Nat}
    (hm : m = ReplicaMsg.append e s p)
    (hPos : 0 < msgEpoch m) :
    0 < e := by
  subst hm
  simp only [msgEpoch] at hPos
  assumption

/-- DRILL 3.6d (`subst` where `rw` fails — dependent `Fin` transport).
TRY `rw [h1]` FIRST to see the `motive is not type correct` error: `idx` and `hVal`
both depend on `n1`. Then replace it with `subst h1; subst h2`—`idx` is transported
automatically to `Fin (k + 1)` with zero `Fin.cast` boilerplate. -/
theorem subst_dependent_fin {n1 n2 k : Nat}
    (slotVal : (n : Nat) → Fin n → Nat)
    (h1 : n1 = n2) (h2 : n2 = k + 1)
    (idx : Fin n1) (hVal : slotVal n1 idx = 42) :
    ∃ j : Fin (k + 1), slotVal (k + 1) j = 42 := by
  subst h1 h2
  refine ⟨idx, ?_⟩
  assumption

/-- DRILL 3.6e (Combo — `subst` first to normalize, then `suffices` to reduce).
Use `subst hm` and `subst hFloor` (or `subst_vars`) to expose `ReplicaMsg.append`
and substitute `floor` inside `he`, then use `suffices h : 10 ≤ e by ...` to hand
off the final bound to `omega`. -/
theorem subst_and_suffices_combo
    (Accepted : ReplicaMsg → Prop)
    (hRule : ∀ e s p, 10 ≤ e → Accepted (ReplicaMsg.append e s p))
    {m : ReplicaMsg} {e s p floor : Nat}
    (hm : m = ReplicaMsg.append e s p)
    (hFloor : floor = 10)
    (he : floor + 2 ≤ e) :
    Accepted m := by
  subst hm hFloor
  apply hRule
  · omega

-- ============================================================================
-- PART 5: THE `Prop` VS `Type` FIREWALL, `Subtype` & BOUNDED WITNESS SEARCH (5.1 – 5.14)
-- ============================================================================
-- Goal: Master `Subtype` (`{ x : α // P x }`), see why `Subtype.ext` eliminates
-- dependent-pair transport hell, build invariant-carrying storage structures,
-- and cross `Prop → Type` constructively on bounded domains via `DecidablePred`!

abbrev BoundedCounter (cap : Nat) : Type := { n : Nat // n ≤ cap }

def zeroCounter (cap : Nat) : BoundedCounter cap :=
  ⟨0, by omega⟩

def incClamped {cap : Nat} (c : BoundedCounter cap) : BoundedCounter cap :=
  if h : c.val + 1 ≤ cap then
    ⟨c.val + 1, h⟩
  else
    ⟨cap, by omega⟩

def decCounter {cap : Nat} (c : BoundedCounter cap) : BoundedCounter cap :=
  ⟨c.val - 1, by omega⟩

/-- Refined WAL index watermark: `commitIdx ≤ logLen` baked into `Subtype`. -/
structure WALBounds where
  commitIdx : Nat
  logLen    : Nat
  deriving DecidableEq, Repr

abbrev ValidWALBounds : Type := { w : WALBounds // w.commitIdx ≤ w.logLen }

def appendWALEntry (w : ValidWALBounds) : ValidWALBounds :=
  ⟨{ w.val with logLen := w.val.logLen + 1 }, by have := w.property; dsimp; omega⟩

def advanceWALCommit (w : ValidWALBounds) (newCommit : Nat) : ValidWALBounds :=
  if h : newCommit ≤ w.val.logLen ∧ w.val.commitIdx ≤ newCommit then
    ⟨{ w.val with commitIdx := newCommit }, h.1⟩
  else
    w

def findBoundedWitness (P : Nat → Prop) [DecidablePred P] :
    (bound : Nat) → Option { n : Nat // n ≤ bound ∧ P n }
  | 0 =>
    if h0 : P 0 then some ⟨0, ⟨by omega, h0⟩⟩ else none
  | b + 1 =>
    match findBoundedWitness P b with
    | some ⟨n, ⟨hle, hp⟩⟩ => some ⟨n, ⟨by omega, hp⟩⟩
    | none =>
      if hb : P (b + 1) then some ⟨b + 1, ⟨by omega, hb⟩⟩ else none

/-- EXERCISE 5.1: Kernel proof irrelevance (`proof_irrel_prop`). -/
theorem proof_irrel_prop {P : Prop} (h1 h2 : P) : h1 = h2 := rfl

/-- EXERCISE 5.2: Zero-transport `Subtype` equality (`subtype_eq_iff_val`).
`Subtype.ext` requires ZERO casts! -/
theorem subtype_eq_iff_val {α : Type} {P : α → Prop}
    (u v : { x : α // P x }) : u = v ↔ u.val = v.val := by
  constructor
  · intro h
    subst h
    rfl
  · intro h
    grind only

/-- EXERCISE 5.3: `Subtype.val` is injective (`subtype_val_injective`). -/
theorem subtype_val_injective {α : Type} {P : α → Prop}
  {u v : { x : α // P x }} (h : u.val = v.val) : u = v := (subtype_eq_iff_val u v).mpr h

/-- EXERCISE 5.4: Below capacity, `incClamped` increments `.val` by `1` (`incClamped_val_lt`). -/
theorem incClamped_val_lt {cap : Nat} (c : BoundedCounter cap) (hlt : c.val < cap) :
    (incClamped c).val = c.val + 1 := by
  simp only [incClamped]
  by_cases h: c.val + 1 ≤ cap <;> simp [h]
  · omega

/-- EXERCISE 5.5: At capacity, `incClamped` is an exact identity (`incClamped_at_cap`). -/
theorem incClamped_at_cap {cap : Nat} (c : BoundedCounter cap) (heq : c.val = cap) :
  incClamped c = c := by
    grind only [incClamped]

/-- EXERCISE 5.6: `decCounter` cancels `incClamped` below capacity (`dec_incClamped_cancel`). -/
theorem dec_incClamped_cancel {cap : Nat} (c : BoundedCounter cap) (hlt : c.val < cap) :
    decCounter (incClamped c) = c := by
  grind only [decCounter, incClamped]

/-- EXERCISE 5.7: Monotonicity of `incClamped` (`incClamped_mono`). -/
theorem incClamped_mono {cap : Nat} (c₁ c₂ : BoundedCounter cap)
    (hle : c₁.val ≤ c₂.val) : (incClamped c₁).val ≤ (incClamped c₂).val := by
  grind only [incClamped]

/-- EXERCISE 5.8: `advanceWALCommit` is monotonically non-decreasing (`advanceWALCommit_mono`). -/
theorem advanceWALCommit_mono (w : ValidWALBounds) (k : Nat) :
    w.val.commitIdx ≤ (advanceWALCommit w k).val.commitIdx ∧
    (advanceWALCommit w k).val.logLen = w.val.logLen := by
  grind only [advanceWALCommit]

/-- EXERCISE 5.9: `advanceWALCommit` is idempotent (`advanceWALCommit_idem`).
Advancing the commit watermark to `k` twice equals advancing to `k` once! -/
theorem advanceWALCommit_idem (w : ValidWALBounds) (k : Nat) :
    advanceWALCommit (advanceWALCommit w k) k = advanceWALCommit w k := by
  grind only [advanceWALCommit]

/-- EXERCISE 5.10: Crossing the firewall downward `Type → Prop` (`exists_of_subtype` & `nonempty_iff`). -/
theorem subtype_to_prop_bridges {α : Type} {P : α → Prop} :
    ((s : { x : α // P x }) → ∃ x, P x) ∧
    (Nonempty { x : α // P x } ↔ ∃ x, P x) := by
  constructor
  · intro s
    exact ⟨s.val, s.property⟩
  · constructor
    <;> intro ⟨x, hpx⟩
    <;> exact ⟨x, hpx⟩

/-- EXERCISE 5.11: Constructive witness extraction on `Fin 2` (`extractFin2Witness`).
THE FIREWALL IN ACTION: `h : ∃ i : Fin 2, P i` is in `Prop`, while the return type
`{ i : Fin 2 // P i }` is in `Type`! Branch on `if h0 : P ⟨0, by omega⟩` in `Type`,
and unpack `h` ONLY inside the `Prop` proof slot of the `else` branch! -/
def extractFin2Witness {P : Fin 2 → Prop} [DecidablePred P]
    (h : ∃ i : Fin 2, P i) : { i : Fin 2 // P i } := by
  by_cases h0 : P 0
  · exact ⟨0, h0⟩
  · refine ⟨1, ?_⟩
    rcases h with ⟨⟨i, ip⟩ , hi⟩
    grind only

/-- EXERCISE 5.12: `findBoundedWitness` returns the MINIMUM witness `≤ bound` (`findBoundedWitness_minimal`).
Prove by induction on `bound` that if `findBoundedWitness P bound = some w`, then
for every `m < w.val`, `¬P m`! -/
theorem findBoundedWitness_minimal {P : Nat → Prop} [DecidablePred P] :
  ∀ (bound : Nat) (w : { n : Nat // n ≤ bound ∧ P n }),
    findBoundedWitness P bound = some w →
    ∀ m, m < w.val → ¬P m := by
      intro bound w hfind m hm
      suffices ∀ (bound : Nat), (∀ (w : { n : Nat // n ≤ bound ∧ P n }), findBoundedWitness P bound = some w → ∀ m, m < w.val → ¬P m) ∧ (findBoundedWitness P bound = none → ∀ m, m ≤ bound → ¬P m) by
        exact (this bound).1 w hfind m hm
      intro b
      induction b with
      | zero   =>
        grind only [findBoundedWitness]
      | succ n ih =>
        constructor
        · intro w' hfind' m' hm'
          simp [findBoundedWitness] at hfind'
          cases hprev : findBoundedWitness P n with
                | some w0 =>
                  simp [hprev] at hfind'
                  subst hfind'
                  exact ih.1 w0 hprev m' hm'
                | none =>
                  simp [hprev] at hfind'
                  rcases hfind' with ⟨_, rfl⟩
                  exact ih.2 hprev m' (by grind only)
        · -- `none` case for `n + 1`
          intro hnone m' hm'
          simp [findBoundedWitness] at hnone
          cases hprev : findBoundedWitness P n with
          | some w0 => simp [hprev] at hnone
          | none =>
            simp [hprev] at hnone
            by_cases hmn : m' ≤ n
            · exact ih.2 hprev m' hmn
            · have : m' = n + 1 := by omega
              subst this
              exact hnone
            · -- redo this one !

/-- EXERCISE 5.13: Completeness of `findBoundedWitness` (`findBoundedWitness_isSome_of_exists`). -/
theorem findBoundedWitness_isSome_of_exists {P : Nat → Prop} [DecidablePred P]
    (bound : Nat) (hex : ∃ n, n ≤ bound ∧ P n) :
    ∃ w, findBoundedWitness P bound = some w := by
  sorry

/-- EXERCISE 5.14: Constructive bounded `Nat` witness extractor (`extractBoundedNatWitness`).
Zero `Classical.choice`! Uses `findBoundedWitness` in `Type` and `False.elim` on `none`. -/
def extractBoundedNatWitness {P : Nat → Prop} [DecidablePred P]
    (bound : Nat) (hex : ∃ n, n ≤ bound ∧ P n) : { n : Nat // n ≤ bound ∧ P n } :=
  sorry


-- ============================================================================
-- PART 6: BOOLEAN REFLECTION, `Decidable`, `dite`, `split` & `List.all`/`any` (6.1 – 6.16)
-- ============================================================================
-- Goal: Master the two-way reflection bridge (`Bool` ↔ `Prop`) for both atomic
-- guards (`checkPacketBool`) AND bounded list quantifiers (`List.all` / `List.any`),
-- turning declarative log/quorum specs into `Decidable` checkers!

inductive Reflects (P : Prop) : Bool → Prop where
  | ofTrue  (hp : P)   : Reflects P true
  | ofFalse (hnp : ¬P) : Reflects P false

def safeHeadroom (used cap : Nat) : { r : Nat // r ≤ cap } :=
  if h : used ≤ cap then
    ⟨cap - used, by omega⟩
  else
    ⟨0, by omega⟩

inductive LoadBand : Type where
  | idle     : LoadBand
  | nominal  : LoadBand
  | elevated : LoadBand
  | shed     : LoadBand
  deriving DecidableEq, Repr

def classifyLoad (inflight softCap hardCap : Nat) : LoadBand :=
  if inflight = 0 then
    LoadBand.idle
  else if inflight ≤ softCap then
    LoadBand.nominal
  else if inflight ≤ hardCap then
    LoadBand.elevated
  else
    LoadBand.shed

structure Packet where
  version    : Nat
  headerLen  : Nat
  totalLen   : Nat
  checksumOk : Bool
  deriving DecidableEq, Repr

def checkPacketBool (pkt : Packet) : Bool :=
  (pkt.version == 4) &&
  (20 ≤ pkt.headerLen) &&
  (pkt.headerLen ≤ pkt.totalLen) &&
  pkt.checksumOk

structure ValidPacket (pkt : Packet) : Prop where
  version_eq     : pkt.version = 4
  header_min     : 20 ≤ pkt.headerLen
  len_consistent : pkt.headerLen ≤ pkt.totalLen
  checksum_valid : pkt.checksumOk = true

/-- EXERCISE 6.1: `Reflects P b` implies `P ↔ (b = true)` (`reflects_iff`). -/
theorem reflects_iff {P : Prop} {b : Bool} (hr : Reflects P b) : P ↔ (b = true) := by
  sorry

/-- EXERCISE 6.2: `P ↔ (b = true)` builds `Reflects P b` (`reflects_of_iff`). -/
theorem reflects_of_iff {P : Prop} {b : Bool} (h : P ↔ (b = true)) : Reflects P b := by
  sorry

/-- EXERCISE 6.3: Boolean negation `!b` reflects `¬P` (`reflects_not`). -/
theorem reflects_not {P : Prop} {b : Bool} (hr : Reflects P b) : Reflects (¬P) (!b) := by
  sorry

/-- EXERCISE 6.4: Boolean `&&` and `||` reflect `∧` and `∨` (`reflects_and_or`). -/
theorem reflects_and_or {P Q : Prop} {b₁ b₂ : Bool}
    (hr₁ : Reflects P b₁) (hr₂ : Reflects Q b₂) :
    Reflects (P ∧ Q) (b₁ && b₂) ∧ Reflects (P ∨ Q) (b₁ || b₂) := by
  sorry

/-- EXERCISE 6.5: Boolean `(!b₁ || b₂)` reflects implication `P → Q` (`reflects_imp`).
Notice that while general `(P → Q) ↔ (¬P ∨ Q)` is classical, for reflected propositions
`(!b₁ || b₂)` reflects `P → Q` purely constructively by case-splitting `hr₁` and `hr₂`! -/
theorem reflects_imp {P Q : Prop} {b₁ b₂ : Bool}
    (hr₁ : Reflects P b₁) (hr₂ : Reflects Q b₂) : Reflects (P → Q) (!b₁ || b₂) := by
  sorry

/-- EXERCISE 6.6: Lean's `decide P` satisfies `Reflects P (decide P)` (`reflects_decide_bridge`). -/
theorem reflects_decide_bridge (P : Prop) [Decidable P] : Reflects P (decide P) :=
  sorry

/-- EXERCISE 6.7: Constructive De Morgan IV for `Decidable` propositions (`decidable_not_and_iff`).
While `¬(P ∧ Q) → ¬P ∨ ¬Q` fails constructively in general, once `[Decidable P]` is available
(e.g., any numeric/boolean protocol guard!), we can split `if hp : P` constructively! -/
theorem decidable_not_and_iff (P Q : Prop) [Decidable P] :
    ¬(P ∧ Q) ↔ (¬P ∨ ¬Q) := by
  sorry

/-- EXERCISE 6.8: Decidable `&&` false-reflection (`decide_and_eq_false_iff`). -/
theorem decide_and_eq_false_iff (P Q : Prop) [Decidable P] [Decidable Q] :
    (decide P && decide Q) = false ↔ (¬P ∨ ¬Q) := by
  sorry

/-- EXERCISE 6.9: Reasoning across dependent `if` (`dite`) (`safeHeadroom_spec`). -/
theorem safeHeadroom_spec (used cap : Nat) :
    (safeHeadroom used cap).val + (if used ≤ cap then used else cap) = cap := by
  sorry

/-- EXERCISE 6.10: Guard splitting on `classifyLoad` (`classifyLoad_never_shed_below_hard`). -/
theorem classifyLoad_never_shed_below_hard (inflight softCap hardCap : Nat)
    (hle : inflight ≤ hardCap) : classifyLoad inflight softCap hardCap ≠ LoadBand.shed := by
  sorry

/-- EXERCISE 6.11: Bidirectional characterization of `.shed` (`classifyLoad_shed_iff`).
Practice `by_cases` / `split` on cascading load-shedding thresholds! -/
theorem classifyLoad_shed_iff (inflight softCap hardCap : Nat)
    (hCap : softCap ≤ hardCap) :
    classifyLoad inflight softCap hardCap = LoadBand.shed ↔ hardCap < inflight := by
  sorry

/-- EXERCISE 6.12: Soundness & completeness of `checkPacketBool` (`checkPacketBool_iff`). -/
theorem checkPacketBool_iff (pkt : Packet) :
    checkPacketBool pkt = true ↔ ValidPacket pkt := by
  sorry

/-- EXERCISE 6.13: Synthesizing `Decidable (ValidPacket pkt)` via `decidable_of_iff` (`decideValidPacket`). -/
def decideValidPacket (pkt : Packet) : Decidable (ValidPacket pkt) :=
  sorry

/-- Custom executable universal check over a list (`allCheck`). -/
def allCheck {α : Type} (p : α → Bool) : List α → Bool
  | []      => true
  | x :: xs => p x && allCheck p xs

/-- Custom executable existential check over a list (`anyCheck`). -/
def anyCheck {α : Type} (p : α → Bool) : List α → Bool
  | []      => false
  | x :: xs => p x || anyCheck p xs

/-- EXERCISE 6.14: Universal list reflection (`allCheck_iff_forall_mem`).
Turns `∀ x ∈ log, P x` into an executable loop! Induct on `xs` and use `Bool.and_eq_true`. -/
theorem allCheck_iff_forall_mem {α : Type} (P : α → Prop) [DecidablePred P] (xs : List α) :
    allCheck (fun x => decide (P x)) xs = true ↔ (∀ x ∈ xs, P x) := by
  sorry

/-- EXERCISE 6.15: Existential list reflection (`anyCheck_iff_exists_mem`).
Turns `∃ x ∈ quorumResponses, P x` into an executable loop! -/
theorem anyCheck_iff_exists_mem {α : Type} (P : α → Prop) [DecidablePred P] (xs : List α) :
    anyCheck (fun x => decide (P x)) xs = true ↔ (∃ x ∈ xs, P x) := by
  sorry

/-- EXERCISE 6.16: Synthesizing `Decidable (∀ x ∈ batch, P x)` (`decideBatchAll`).
Combine `allCheck_iff_forall_mem` + `decidable_of_iff` so any decidable entry invariant
can be lifted to an entire WAL/packet batch decision procedure! -/
def decideBatchAll {α : Type} (P : α → Prop) [DecidablePred P] (batch : List α) :
    Decidable (∀ x ∈ batch, P x) :=
  sorry



-- ============================================================================
-- PART 7: PARTIAL EVALUATORS (`Option`, `Except`) & MULTI-STEP `execTrace` (7.1 – 7.14)
-- ============================================================================
-- Goal: Production protocol evaluators rarely return bare states; they return
-- `Option State` (enabled/disabled transitions) or `Except Err State` (typed
-- wire/storage rejection codes). Master monadic chaining, `some`/`none`/`ok`/`error`
-- inversion lemmas, multi-step `execTrace` append/snoc decomposition, and
-- exact failure-prefix attribution on batch traces!

def optMap {α β : Type} (f : α → β) : Option α → Option β
  | none   => none
  | some x => some (f x)

def optBind {α β : Type} : Option α → (α → Option β) → Option β
  | none,   _ => none
  | some x, f => f x

def exceptBind {ε α β : Type} : Except ε α → (α → Except ε β) → Except ε β
  | Except.error e, _ => Except.error e
  | Except.ok x,    f => f x

def execTrace {S A : Type} (step : S → A → Option S) : S → List A → Option S
  | s, []      => some s
  | s, a :: as => optBind (step s a) (fun s' => execTrace step s' as)

def execTraceExcept {ε S A : Type} (step : S → A → Except ε S) : S → List A → Except ε S
  | s, []      => Except.ok s
  | s, a :: as => exceptBind (step s a) (fun s' => execTraceExcept step s' as)

/-- EXERCISE 7.1: Inversion of `optMap` on `some` (`optMap_eq_some_iff`). -/
theorem optMap_eq_some_iff {α β : Type} (f : α → β) (oa : Option α) (y : β) :
    optMap f oa = some y ↔ ∃ x, oa = some x ∧ f x = y := by
  sorry

/-- EXERCISE 7.2: Functor composition law for `optMap` (`optMap_comp`). -/
theorem optMap_comp {α β γ : Type} (f : α → β) (g : β → γ) (oa : Option α) :
    optMap g (optMap f oa) = optMap (fun x => g (f x)) oa := by
  sorry

/-- EXERCISE 7.3: Inversion of `optBind` on `some` (`optBind_eq_some_iff`).
Used in EVERY multi-step evaluator soundness proof: a pipeline `optBind oa f`
returns `some y` iff the first stage succeeded with `some x` and `f x = some y`! -/
theorem optBind_eq_some_iff {α β : Type} (oa : Option α) (f : α → Option β) (y : β) :
    optBind oa f = some y ↔ ∃ x, oa = some x ∧ f x = some y := by
  sorry

/-- EXERCISE 7.4: Inversion of `optBind` on `none` (`optBind_eq_none_iff`).
A 2-stage pipeline aborts (`none`) iff Stage 1 aborted OR Stage 1 returned `some x`
and Stage 2 aborted on `x`! -/
theorem optBind_eq_none_iff {α β : Type} (oa : Option α) (f : α → Option β) :
    optBind oa f = none ↔ (oa = none ∨ ∃ x, oa = some x ∧ f x = none) := by
  sorry

/-- EXERCISE 7.5: Monad laws for `optBind` (`optBind_monad_laws`). -/
theorem optBind_monad_laws {α β γ : Type} (x : α) (oa : Option α)
    (f : α → Option β) (g : β → Option γ) :
    optBind (some x) f = f x ∧
    optBind oa some = oa ∧
    optBind (optBind oa f) g = optBind oa (fun a => optBind (f a) g) := by
  sorry

/-- EXERCISE 7.6: Inversion of `exceptBind` on `.ok` (`exceptBind_eq_ok_iff`). -/
theorem exceptBind_eq_ok_iff {ε α β : Type}
    (r : Except ε α) (f : α → Except ε β) (y : β) :
    exceptBind r f = Except.ok y ↔ ∃ x, r = Except.ok x ∧ f x = Except.ok y := by
  sorry

/-- EXERCISE 7.7: Inversion of `exceptBind` on `.error` (`exceptBind_eq_error_iff`).
Notice how typed errors propagate: either Stage 1 threw `e`, or Stage 1 produced `x`
and Stage 2 threw `e`! -/
theorem exceptBind_eq_error_iff {ε α β : Type}
    (r : Except ε α) (f : α → Except ε β) (e : ε) :
    exceptBind r f = Except.error e ↔
      (r = Except.error e ∨ ∃ x, r = Except.ok x ∧ f x = Except.error e) := by
  sorry

/-- EXERCISE 7.8: Associativity of `exceptBind` (`exceptBind_assoc`). -/
theorem exceptBind_assoc {ε α β γ : Type}
    (r : Except ε α) (f : α → Except ε β) (g : β → Except ε γ) :
    exceptBind (exceptBind r f) g = exceptBind r (fun x => exceptBind (f x) g) := by
  sorry

/-- EXERCISE 7.9: Singleton & `cons` inversion for `execTrace` (`execTrace_cons_iff`). -/
theorem execTrace_cons_iff {S A : Type} (step : S → A → Option S)
    (s s'' : S) (a : A) (as : List A) :
    execTrace step s [a] = step s a ∧
    (execTrace step s (a :: as) = some s'' ↔
      ∃ s', step s a = some s' ∧ execTrace step s' as = some s'') := by
  sorry

/-- EXERCISE 7.10: Trace concatenation homomorphism (`execTrace_append`).
Running `as₁ ++ as₂` from `s` equals running `as₁` and feeding the intermediate
state (if `some`) into `as₂`!
Hint: `induction as₁ generalizing s` + `optBind_monad_laws` (or `cases step s hd`)! -/
theorem execTrace_append {S A : Type} (step : S → A → Option S)
    (s : S) (as₁ as₂ : List A) :
    execTrace step s (as₁ ++ as₂) =
      optBind (execTrace step s as₁) (fun sMid => execTrace step sMid as₂) := by
  sorry

/-- EXERCISE 7.11: Snoc (`as ++ [a]`) decomposition (`execTrace_snoc_iff`).
Essential when inducting backward from the latest log entry in Raft/WAL traces! -/
theorem execTrace_snoc_iff {S A : Type} (step : S → A → Option S)
    (s s'' : S) (as : List A) (a : A) :
    execTrace step s (as ++ [a]) = some s'' ↔
      ∃ sMid, execTrace step s as = some sMid ∧ step sMid a = some s'' := by
  sorry

/-- EXERCISE 7.12: Multi-step inductive invariant preservation (`execTrace_preserves_inv`).
If every single `some` step preserves `Inv`, then any arbitrarily long accepted trace
preserves `Inv`! Hint: `induction trace generalizing s₀`. -/
theorem execTrace_preserves_inv {S A : Type}
    (step : S → A → Option S) (Inv : S → Prop)
    (hStep : ∀ s a s', Inv s → step s a = some s' → Inv s')
    (s₀ sFinal : S) (trace : List A)
    (hInit : Inv s₀) (hRun : execTrace step s₀ trace = some sFinal) :
    Inv sFinal := by
  sorry

/-- EXERCISE 7.13: Multi-step invariant preservation for `Except`-typed evaluators (`execTraceExcept_preserves_inv`). -/
theorem execTraceExcept_preserves_inv {ε S A : Type}
    (step : S → A → Except ε S) (Inv : S → Prop)
    (hStep : ∀ s a s', Inv s → step s a = Except.ok s' → Inv s')
    (s₀ sFinal : S) (trace : List A)
    (hInit : Inv s₀) (hRun : execTraceExcept step s₀ trace = Except.ok sFinal) :
    Inv sFinal := by
  sorry

/-- EXERCISE 7.14: Exact batch failure attribution (`execTraceExcept_error_decomp`).
When a WAL replay or transaction batch fails with `Except.error e`, prove there exists
an exact accepted `prefix`, a failing command `badCmd`, an unexecuted `suffix`, and
a pre-failure state `sMid` where `badCmd` threw `e`! -/
theorem execTraceExcept_error_decomp {ε S A : Type}
    (step : S → A → Except ε S) (s₀ : S) (trace : List A) (e : ε)
    (hErr : execTraceExcept step s₀ trace = Except.error e) :
    ∃ (pre : List A) (badCmd : A) (suf : List A) (sMid : S),
      trace = pre ++ badCmd :: suf ∧
      execTraceExcept step s₀ pre = Except.ok sMid ∧
      step sMid badCmd = Except.error e := by
  sorry


-- ============================================================================
-- PART 8: CLASSICAL LOGIC & NONCOMPUTABLE SCHEDULER CHOICE (`Classical.choose`) (8.1 – 8.12)
-- ============================================================================
-- Goal: Understand EXACTLY where constructive proofs end and `Classical.em` /
-- `Classical.choose` begin. In `Cslib` (`FLP.lean`, `LTS/Total.lean`, `OmegaSequence`),
-- infinite fair adversary schedules and `chooseFLTS` extract witnesses from `∃`
-- into `Type` via `Classical.choose` — marking definitions `noncomputable` and
-- adding `Classical.choice` to `#print axioms`!

macro "by_contra " h:ident : tactic =>
  `(tactic| refine Classical.byContradiction (fun $h => ?_))

def Serial {S : Type} (step : S → S → Prop) : Prop :=
  ∀ s, ∃ s', step s s'

/-- Mirrors `Cslib.LTS.Total.chooseFLTS`: turns a serial relation in `Prop`
    into a deterministic next-state function in `Type` via `Classical.choose`! -/
noncomputable def chooseNext {S : Type} (step : S → S → Prop)
    (hSer : Serial step) (s : S) : S :=
  Classical.choose (hSer s)

noncomputable def runSchedule {S : Type} (step : S → S → Prop)
    (hSer : Serial step) : S → Nat → S
  | s, 0     => s
  | s, n + 1 => runSchedule step hSer (chooseNext step hSer s) n

/-- EXERCISE 8.1: Classical double-negation elimination & reverse contraposition (`classical_dne_and_contrapose`). -/
theorem classical_dne_and_contrapose {P Q : Prop} :
    (¬¬P ↔ P) ∧ ((¬Q → ¬P) ↔ (P → Q)) := by
  sorry

/-- EXERCISE 8.2: Peirce's Law (`peirce_law`).
Unprovable constructively; 3 lines with `by_cases hp : P`! -/
theorem peirce_law {P Q : Prop} : ((P → Q) → P) → P := by
  sorry

/-- EXERCISE 8.3: Material implication (`material_implication_iff`). -/
theorem material_implication_iff {P Q : Prop} : (P → Q) ↔ (¬P ∨ Q) := by
  sorry

/-- EXERCISE 8.4: Negating an implication (`not_imp_iff_and_not`).
Consulting essential: refuting a conditional claim `Guard → Safe` is equivalent
to exhibiting a concrete state where `Guard` holds AND `¬Safe`! -/
theorem not_imp_iff_and_not {P Q : Prop} : ¬(P → Q) ↔ (P ∧ ¬Q) := by
  sorry

/-- EXERCISE 8.5: Classical De Morgan IV (`classical_demorgan_not_and`). -/
theorem classical_demorgan_not_and {P Q : Prop} : ¬(P ∧ Q) ↔ (¬P ∨ ¬Q) := by
  sorry

/-- EXERCISE 8.6: Distributing implication over disjunction (`imp_or_distrib_classical`). -/
theorem imp_or_distrib_classical {P Q R : Prop} :
    (P → Q ∨ R) ↔ (P → Q) ∨ (P → R) := by
  sorry

/-- EXERCISE 8.7: Negating a universal invariant (`not_forall_iff_exists_not`).
Turns `¬(∀ s, Reachable s → Safe s)` into an existential bug witness! -/
theorem not_forall_iff_exists_not {α : Type} {P : α → Prop} :
    (¬∀ x, P x) ↔ (∃ x, ¬P x) := by
  sorry

/-- EXERCISE 8.8: Pulling a constant disjunction out of `∀` (`forall_or_const_classical`). -/
theorem forall_or_const_classical {α : Type} {P : α → Prop} {R : Prop} :
    (∀ x, P x ∨ R) ↔ (∀ x, P x) ∨ R := by
  sorry

/-- EXERCISE 8.9: The Canary Node Lemma / Drinker's Paradox (`canary_node_lemma`).
In any non-empty cluster (`Nonempty Node`), prove classically there exists a node
`canary` such that IF `canary` is healthy, EVERY node in the cluster is healthy!
Hint: `by_cases hAll : ∀ n, Healthy n`; if false, apply `not_forall_iff_exists_not`! -/
theorem canary_node_lemma {Node : Type} [Nonempty Node] (Healthy : Node → Prop) :
    ∃ canary : Node, Healthy canary → ∀ n : Node, Healthy n := by
  sorry

/-- EXERCISE 8.10: Specification & deterministic collapse of `chooseNext` (`chooseNext_spec_and_unique`).
Use `Classical.choose_spec` to prove `chooseNext` always takes a valid `step`, and
when `step` is deterministic, `chooseNext` is uniquely forced! -/
theorem chooseNext_spec_and_unique {S : Type} (step : S → S → Prop) (hSer : Serial step) :
    (∀ s, step s (chooseNext step hSer s)) ∧
    ((∀ s s₁ s₂, step s s₁ → step s s₂ → s₁ = s₂) →
      ∀ s s', step s s' → chooseNext step hSer s = s') := by
  sorry

/-- EXERCISE 8.11: Invariant preservation along `runSchedule` (`runSchedule_preserves_inv`).
Hint: `induction n generalizing s` + `(chooseNext_spec_and_unique step hSer).1`! -/
theorem runSchedule_preserves_inv {S : Type} (step : S → S → Prop) (hSer : Serial step)
    (Inv : S → Prop) (hStep : ∀ s s', Inv s → step s s' → Inv s') :
    ∀ (n : Nat) (s : S), Inv s → Inv (runSchedule step hSer s n) := by
  sorry

/-- EXERCISE 8.12: Axiom of Choice in action — Right inverse of a surjective decoder (`rightInverse_of_surjective`).
If `decode : WireBytes → Msg` is surjective (`∀ m, ∃ raw, decode raw = m`), construct a
right-inverse encoder `encode : Msg → WireBytes` in `Prop` (`∃ encode, ∀ m, decode (encode m) = m`)
using `fun m => Classical.choose (hSurj m)`! -/
theorem rightInverse_of_surjective {α β : Type} (decode : α → β)
    (hSurj : ∀ b : β, ∃ a : α, decode a = b) :
    ∃ encode : β → α, ∀ b : β, decode (encode b) = b := by
  sorry


-- ============================================================================
-- PART 9: EXTENSIONALITY, `Nat` UNDERFLOW BUGS & `Cslib` `@[grind]` AUTOMATION (9.1 – 9.14)
-- ============================================================================
-- Goal:
--   1. Prove equality of node maps (`funext`), predicate sets (`propext`), and
--      protocol records (`@[ext]`).
--   2. Master the 4 `Nat` truncated-subtraction hazards (`0 - k = 0`) that cause
--      real specification bugs in timeout/lease/CoDel proofs (`FailAtScale.lean`).
--   3. Wield `Cslib`'s signature `@[grind =]`, `@[grind →]`, `@[grind .]` E-matching
--      automation (`Cslib/Init.lean`).

def updateMap {K : Type} [DecidableEq K] {V : Type} (m : K → V) (k : K) (v : V) : K → V :=
  fun x => if x = k then v else m x

@[ext]
structure WirePacket where
  epoch    : Nat
  seq      : Nat
  payload  : Nat
  traceTag : Nat
  deriving DecidableEq, Repr

def scrubTraceTag (p : WirePacket) : WirePacket :=
  { p with traceTag := 0 }

-- --- Tier A: Extensionality (`funext`, `propext`, `@[ext]`) & `calc` (9.1 – 9.7) ---

/-- EXERCISE 9.1: Read-over-write laws for `updateMap` (`updateMap_self_and_ne`). -/
theorem updateMap_self_and_ne {K : Type} [DecidableEq K] {V : Type}
    (m : K → V) (k k' : K) (v : V) :
    updateMap m k v k = v ∧ (k' ≠ k → updateMap m k v k' = m k') := by
  sorry

/-- EXERCISE 9.2: Shadowing overwrite law via `funext` (`updateMap_shadow`). -/
theorem updateMap_shadow {K : Type} [DecidableEq K] {V : Type}
    (m : K → V) (k : K) (v₁ v₂ : V) :
    updateMap (updateMap m k v₁) k v₂ = updateMap m k v₂ := by
  sorry

/-- EXERCISE 9.3: Disjoint-key write commutativity via `funext` (`updateMap_comm`).
Used constantly in `Cslib` (`Store.subst_comm_of_ne`) when two distinct nodes `k₁ ≠ k₂`
take concurrent local transitions! -/
theorem updateMap_comm {K : Type} [DecidableEq K] {V : Type}
    (m : K → V) {k₁ k₂ : K} (hne : k₁ ≠ k₂) (v₁ v₂ : V) :
    updateMap (updateMap m k₁ v₁) k₂ v₂ = updateMap (updateMap m k₂ v₂) k₁ v₁ := by
  sorry

/-- EXERCISE 9.4: Trivial write identity via `funext` (`updateMap_same`). -/
theorem updateMap_same {K : Type} [DecidableEq K] {V : Type}
    (m : K → V) (k : K) :
    updateMap m k (m k) = m := by
  sorry

/-- EXERCISE 9.5: Predicate set extensionality via `funext` + `propext` (`pred_set_ext`). -/
theorem pred_set_ext {α : Type} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) : P = Q := by
  sorry

/-- EXERCISE 9.6: Record extensionality via `@[ext]` (`scrubTraceTag_idem_and_eq`).
Prove idempotence AND prove two packets differing only in `traceTag` become equal
after `scrubTraceTag` using `ext`! -/
theorem scrubTraceTag_idem_and_eq (p₁ p₂ : WirePacket)
    (he : p₁.epoch = p₂.epoch) (hs : p₁.seq = p₂.seq) (hp : p₁.payload = p₂.payload) :
    scrubTraceTag (scrubTraceTag p₁) = scrubTraceTag p₁ ∧
    scrubTraceTag p₁ = scrubTraceTag p₂ := by
  sorry

/-- EXERCISE 9.7: Structured `calc` SLA latency budget proof (`commit_latency_within_sla`).
Write an explicit `calc` chain (or `omega`, then rewrite as a `calc` block to practice
readable consulting audit chains!) bounding `2 * netRttHalf + walFsync + quorumCpu ≤ slaMs`. -/
theorem commit_latency_within_sla (netRttHalf walFsync quorumCpu slaMs : Nat)
    (hNet : netRttHalf ≤ 2) (hWal : walFsync ≤ 4) (hCpu : quorumCpu ≤ 1)
    (hSla : 10 ≤ slaMs) :
    2 * netRttHalf + walFsync + quorumCpu < slaMs := by
  sorry

-- --- Tier B: The 4 `Nat` Truncated-Subtraction Specification Traps (9.8 – 9.11) ---
-- In Lean, `Nat.sub` saturates at `0`: `3 - 10 = 0`!
-- Every formal methods consultant must recognize on sight which `Nat` subtraction
-- idioms are secretly broken and which strict inequalities survive!

/-- EXERCISE 9.8: Trap 1 — `(a - b) + b = a` FAILS without `b ≤ a` (`nat_sub_add_audit`). -/
theorem nat_sub_add_audit :
    (∃ a b : Nat, (a - b) + b ≠ a) ∧
    (∀ a b : Nat, b ≤ a → (a - b) + b = a) := by
  sorry

/-- EXERCISE 9.9: Maurer's Strict `<` Survivor (`maurer_strict_lt_equiv`).
In `MetastableByDesign/Papers/FailAtScale.lean` (`wangleAssignBudget`), Luke Maurer's
LIFO/FIFO idle-window check wrote `lastEmpty < now - window` with STRICT `<`.
Prove this is ACTUALLY equivalent to `lastEmpty + window < now` for ALL `Nat`s
(because when `now ≤ window`, `now - window = 0`, making `lastEmpty < 0` `False`!). -/
theorem maurer_strict_lt_equiv (lastEmpty now window : Nat) :
    lastEmpty < now - window ↔ lastEmpty + window < now := by
  sorry

/-- EXERCISE 9.10: Trap 2 — CoDel's Non-Strict `≤` Cold-Start Bug (`codel_le_underflow_bug`).
Change `<` to `≤` (`firstAbove ≤ now - interval`), and at cold start (`firstAbove = 0`,
`now = 3`, `interval = 100`), `0 ≤ 3 - 100` evaluates `0 ≤ 0` (`True`!), triggering
spurious packet drops 97ms before the CoDel sojourn interval has elapsed! -/
theorem codel_le_underflow_bug :
    ∃ firstAbove now interval : Nat,
      (firstAbove ≤ now - interval) ∧ ¬(firstAbove + interval ≤ now) := by
  sorry

/-- EXERCISE 9.11: Trap 3 — TTL Freshness Check Under Clock Skew (`ttl_clock_skew_underflow_bug`).
Suppose a replica checks message freshness via `now - sent ≤ ttl`.
Prove that if a sender's clock is skewed AHEAD of `now` (`now < sent`), `now - sent`
saturates to `0 ≤ ttl`, accepting arbitrarily skewed future timestamps! Then prove
the safe `Nat` formulation `sent ≤ now ∧ now ≤ sent + ttl` rejects `now < sent`. -/
theorem ttl_clock_skew_underflow_bug :
    (∃ sent now ttl : Nat, now + 1000 < sent ∧ (now - sent ≤ ttl)) ∧
    (∀ sent now ttl : Nat, (sent ≤ now ∧ now ≤ sent + ttl) → ¬(now < sent)) := by
  sorry

-- --- Tier C: `Cslib` `@[grind]` E-Matching & Rewrite Automation (9.12 – 9.14) ---
-- Across `Cslib` (`FLP.lean`, `DistributedConsistency.lean`, `CCS/Basic.lean`),
-- definitions and lemmas are tagged with:
--   `@[grind =]`  : rewrite equation for `grind`'s E-graph
--   `@[grind →]`  : forward-chaining Horn/implication rule
--   `@[grind .]`  : unconditional fact / introduction rule

section CslibGrindDrills

structure VoteRecord where
  node  : Nat
  epoch : Nat
  val   : Nat
  deriving DecidableEq, Repr

/-- Abstract quorum-intersection + single-vote-per-epoch axiomatization. -/
structure EpochQuorumSpec (Voted : Nat → Nat → Nat → Prop) (InQuorum : Nat → Nat → Prop) : Prop where
  /-- Single vote per node per epoch: a node never casts two different values in one epoch. -/
  vote_unique : ∀ n e v₁ v₂, Voted n e v₁ → Voted n e v₂ → v₁ = v₂
  /-- Every member of quorum `q` for epoch `e` voted for the quorum's chosen value `valOf q`. -/
  quorum_voted : ∀ q n e v, InQuorum n q → Voted q e v → Voted n e v

@[grind =]
def clampInflight (cap x : Nat) : Nat :=
  if x ≤ cap then x else cap

@[grind =]
def scrubEpochFloor (floor e : Nat) : Nat :=
  if e < floor then floor else e

/-- EXERCISE 9.12: Quorum safety via `grind` (`quorum_single_epoch_agreement`).
Given `hUnique` (each node votes for at most one value in epoch `e`), if `n` is in the
intersection of Leader 1's voters (`Voted n e v₁`) and Leader 2's voters (`Voted n e v₂`),
close `v₁ = v₂` in ONE word: `grind`! -/
theorem quorum_single_epoch_agreement
    (Voted : Nat → Nat → Nat → Prop)
    (hUnique : ∀ n e v₁ v₂, Voted n e v₁ → Voted n e v₂ → v₁ = v₂)
    (e v₁ v₂ : Nat)
    (hInter : ∃ witnessNode, Voted witnessNode e v₁ ∧ Voted witnessNode e v₂) :
    v₁ = v₂ := by
  sorry

/-- EXERCISE 9.13: Idempotence & ordering of `@[grind =]` normalizers (`grind_clamp_and_floor`).
Because `clampInflight` and `scrubEpochFloor` are tagged `@[grind =]`, `grind` unfolds,
case-splits `if` guards, and runs linear arithmetic automatically! Test `grind`! -/
theorem grind_clamp_and_floor (cap floor x e : Nat) :
    clampInflight cap (clampInflight cap x) = clampInflight cap x ∧
    clampInflight cap x ≤ cap ∧
    floor ≤ scrubEpochFloor floor e ∧
    scrubEpochFloor floor (scrubEpochFloor floor e) = scrubEpochFloor floor e := by
  sorry

/-- EXERCISE 9.14: Congruence + `@[grind =]` E-graph closure (`grind_congruence_pipeline`).
Notice how `grind` combines uninterpreted function congruence (`encodeTag`) with
`@[grind =]` normalization and linear constraints in a single step! -/
theorem grind_congruence_pipeline (encodeTag : Nat → Nat) (cap a b : Nat)
    (ha : a ≤ cap) (hb : cap ≤ b) (hEq : a = cap) :
    encodeTag (clampInflight cap a) = encodeTag (clampInflight cap b) := by
  sorry

end CslibGrindDrills


-- ============================================================================
-- PART 10: CAPSTONE I — REFLECTED QUORUM & PACKET ADMISSION CONTROLLER (10.1 – 10.12)
-- ============================================================================
-- Goal: Unite Parts 3–9 on a coupled storage leader ingress gate (`GateStep` +
-- `execGateStep` + `ValidGateState` `Subtype` + `execTrace` + `decide`).
--
-- Study the Relational Invariant (`GateInv`):
--   `s.inflight ≤ cfg.maxInflight ∧ (0 < s.inflight → cfg.quorumSize ≤ s.votes)`
-- Why is this non-trivial? Because `advanceEpoch` resets `votes := 0`! If an engineer
-- forgot the `s.inflight = 0` drain guard on `advanceEpoch`, `GateInv` would BREAK!

structure GateConfig where
  quorumSize  : Nat
  maxInflight : Nat
  deriving DecidableEq, Repr

@[ext]
structure GateState where
  epoch         : Nat
  votes         : Nat
  inflight      : Nat
  admittedTotal : Nat
  deriving DecidableEq, Repr

inductive GateReq : Type where
  | grantVote                          : GateReq
  | submit       (pkt : Packet) (reqEpoch : Nat) : GateReq
  | complete                           : GateReq
  | advanceEpoch (newEpoch : Nat)      : GateReq
  deriving DecidableEq, Repr

def initGateState : GateState :=
  { epoch := 0, votes := 0, inflight := 0, admittedTotal := 0 }

/-- Coupled safety invariant:
    1. In-flight requests never exceed `cfg.maxInflight`.
    2. Whenever ANY request is in flight (`0 < s.inflight`), the current epoch
       holds a full quorum (`cfg.quorumSize ≤ s.votes`). -/
def GateInv (cfg : GateConfig) (s : GateState) : Prop :=
  s.inflight ≤ cfg.maxInflight ∧
  (0 < s.inflight → cfg.quorumSize ≤ s.votes)

/-- Priceless relational specification (`Prop`) of legal gate transitions. -/
inductive GateStep (cfg : GateConfig) : GateState → GateReq → GateState → Prop where
  | grantVote (s : GateState) :
      GateStep cfg s GateReq.grantVote
        { s with votes := s.votes + 1 }
  | submit (s : GateState) (pkt : Packet) (reqEpoch : Nat)
      (hPkt    : ValidPacket pkt)
      (hEpoch  : reqEpoch = s.epoch)
      (hQuorum : cfg.quorumSize ≤ s.votes)
      (hCap    : s.inflight < cfg.maxInflight) :
      GateStep cfg s (GateReq.submit pkt reqEpoch)
        { s with inflight := s.inflight + 1, admittedTotal := s.admittedTotal + 1 }
  | complete (s : GateState)
      (hPos : 0 < s.inflight) :
      GateStep cfg s GateReq.complete
        { s with inflight := s.inflight - 1 }
  | advanceEpoch (s : GateState) (newEpoch : Nat)
      (hAdvance : s.epoch < newEpoch)
      (hDrained : s.inflight = 0) :
      GateStep cfg s (GateReq.advanceEpoch newEpoch)
        { s with epoch := newEpoch, votes := 0 }

/-- Cheap executable implementation (`Type`) using Boolean reflection (`checkPacketBool`). -/
def execGateStep (cfg : GateConfig) (s : GateState) (req : GateReq) : Option GateState :=
  match req with
  | GateReq.grantVote =>
    some { s with votes := s.votes + 1 }
  | GateReq.submit pkt reqEpoch =>
    if checkPacketBool pkt && (reqEpoch == s.epoch) &&
       decide (cfg.quorumSize ≤ s.votes) && decide (s.inflight < cfg.maxInflight) then
      some { s with inflight := s.inflight + 1, admittedTotal := s.admittedTotal + 1 }
    else
      none
  | GateReq.complete =>
    if 0 < s.inflight then
      some { s with inflight := s.inflight - 1 }
    else
      none
  | GateReq.advanceEpoch newEpoch =>
    if (s.epoch < newEpoch) && (s.inflight == 0) then
      some { s with epoch := newEpoch, votes := 0 }
    else
      none

abbrev ValidGateState (cfg : GateConfig) : Type :=
  { s : GateState // GateInv cfg s }

/-- EXERCISE 10.1: `GateStep` is deterministic (`gateStep_deterministic`). -/
theorem gateStep_deterministic (cfg : GateConfig) :
    Deterministic (GateStep cfg) := by
  sorry

/-- EXERCISE 10.2: Soundness of `execGateStep` (`execGateStep_sound`).
Every `some s'` returned by `execGateStep` obeys `GateStep`!
Hint: `cases req`, `simp only [execGateStep] at hExec`, `split at hExec`, and `checkPacketBool_iff`. -/
theorem execGateStep_sound (cfg : GateConfig) (s s' : GateState) (req : GateReq)
    (hExec : execGateStep cfg s req = some s') :
    GateStep cfg s req s' := by
  sorry

/-- EXERCISE 10.3: Completeness of `execGateStep` (`execGateStep_complete`).
Every relational `GateStep` transition is accepted (`some s'`) by `execGateStep`! -/
theorem execGateStep_complete (cfg : GateConfig) (s s' : GateState) (req : GateReq)
    (hStep : GateStep cfg s req s') :
    execGateStep cfg s req = some s' := by
  sorry

/-- EXERCISE 10.4: Exact two-way equivalence (`execGateStep_iff_gateStep`). -/
theorem execGateStep_iff_gateStep (cfg : GateConfig) (s s' : GateState) (req : GateReq) :
    execGateStep cfg s req = some s' ↔ GateStep cfg s req s' := by
  sorry

/-- EXERCISE 10.5: `none` iff transition is disabled (`execGateStep_none_iff_disabled`). -/
theorem execGateStep_none_iff_disabled (cfg : GateConfig) (s : GateState) (req : GateReq) :
    execGateStep cfg s req = none ↔ ¬Enabled (GateStep cfg) s req := by
  sorry

/-- EXERCISE 10.6: Unique next state when `submit` guards hold (`submit_existsUnique`). -/
theorem submit_existsUnique (cfg : GateConfig) (s : GateState) (pkt : Packet) (reqEpoch : Nat)
    (hPkt : ValidPacket pkt) (hEpoch : reqEpoch = s.epoch)
    (hQuorum : cfg.quorumSize ≤ s.votes) (hCap : s.inflight < cfg.maxInflight) :
    ∃! s', GateStep cfg s (GateReq.submit pkt reqEpoch) s' := by
  sorry

/-- EXERCISE 10.7: Single-step coupled invariant preservation (`gateStep_preserves_inv`).
Notice where `hDrained : s.inflight = 0` saves the proof in the `.advanceEpoch` branch! -/
theorem gateStep_preserves_inv (cfg : GateConfig) (s s' : GateState) (req : GateReq)
    (hInv : GateInv cfg s) (hStep : GateStep cfg s req s') :
    GateInv cfg s' := by
  sorry

/-- EXERCISE 10.8: Multi-step trace invariant preservation (`execGateTrace_preserves_inv`).
Combine `execTrace_preserves_inv`, `execGateStep_sound`, and `gateStep_preserves_inv`! -/
theorem execGateTrace_preserves_inv (cfg : GateConfig) (trace : List GateReq) (sFinal : GateState)
    (hRun : execTrace (execGateStep cfg) initGateState trace = some sFinal) :
    GateInv cfg sFinal := by
  sorry

/-- EXERCISE 10.9: Monotonicity of `epoch` and `admittedTotal` (`gateStep_monotone_counters`).
Neither `epoch` nor `admittedTotal` can ever decrease across ANY `GateStep`! -/
theorem gateStep_monotone_counters (cfg : GateConfig) (s s' : GateState) (req : GateReq)
    (hStep : GateStep cfg s req s') :
    s.epoch ≤ s'.epoch ∧ s.admittedTotal ≤ s'.admittedTotal := by
  sorry

/-- Refined `Subtype` step wrapper: lifts `execGateStep` directly onto `ValidGateState cfg`! -/
def stepValidGate (cfg : GateConfig) (vs : ValidGateState cfg) (req : GateReq) :
    Option (ValidGateState cfg) :=
  match h : execGateStep cfg vs.val req with
  | none    => none
  | some s' =>
    some ⟨s', gateStep_preserves_inv cfg vs.val s' req vs.property
                (execGateStep_sound cfg vs.val s' req h)⟩

/-- EXERCISE 10.10: Soundness of `stepValidGate` (`stepValidGate_sound`). -/
theorem stepValidGate_sound (cfg : GateConfig) (vs vs' : ValidGateState cfg) (req : GateReq)
    (h : stepValidGate cfg vs req = some vs') :
    GateStep cfg vs.val req vs'.val := by
  sorry

/-- EXERCISE 10.11: Submit-then-complete roundtrip on `ValidGateState` (`submit_complete_roundtrip`).
Use `@[ext]` on `GateState` + `Subtype` unpacking to prove that admitting a valid packet and
immediately completing it restores `epoch`, `votes`, and `inflight`, while incrementing
`admittedTotal` by exactly `1`! -/
theorem submit_complete_roundtrip (cfg : GateConfig) (vs vs₁ : ValidGateState cfg)
    (pkt : Packet) (reqEpoch : Nat)
    (hSub : stepValidGate cfg vs (GateReq.submit pkt reqEpoch) = some vs₁) :
    ∃ vs₂ : ValidGateState cfg,
      stepValidGate cfg vs₁ GateReq.complete = some vs₂ ∧
      vs₂.val = { vs.val with admittedTotal := vs.val.admittedTotal + 1 } := by
  sorry

def sampleGoodPkt : Packet :=
  { version := 4, headerLen := 20, totalLen := 64, checksumOk := true }

def sampleGateCfg : GateConfig :=
  { quorumSize := 2, maxInflight := 4 }

/-- EXERCISE 10.12: Pure-kernel concrete trace audit via `decide` (`concrete_quorum_trace_decide`).
Verify a 6-step lifecycle (2 votes → admit valid packet → complete → advance to epoch 1 →
vote in epoch 1) AND verify that advancing epoch while `inflight = 1` is REJECTED (`none`),
using ZERO classical axioms! -/
theorem concrete_quorum_trace_decide :
    execTrace (execGateStep sampleGateCfg) initGateState
      [ GateReq.grantVote,
        GateReq.grantVote,
        GateReq.submit sampleGoodPkt 0,
        GateReq.complete,
        GateReq.advanceEpoch 1,
        GateReq.grantVote ] =
      some { epoch := 1, votes := 1, inflight := 0, admittedTotal := 1 } ∧
    execTrace (execGateStep sampleGateCfg) initGateState
      [ GateReq.grantVote,
        GateReq.grantVote,
        GateReq.submit sampleGoodPkt 0,
        GateReq.advanceEpoch 1 ] = none := by
  sorry


-- ============================================================================
-- PART 11: CAPSTONE II — EPISTEMIC CLOCK-SKEW AUDIT & STORAGE EPOCH FENCING (11.1 – 11.12)
-- ============================================================================
-- "Implementation is cheap; specification is priceless."
--
-- Consulting Post-Mortem Scenario (Kleppmann's Lease Trap / AWS Storage Fencing):
--   Team A claims: "Storage nodes don't need monotonic fencing epochs! Leader 1
--   checks `localClock + safetyMargin < leaseExpiry` before issuing a write, so
--   Leader 1's write can never land after Leader 2's lease begins at `leaseExpiry`."
--
--   Below, you will:
--   1. Prove Epistemic Indistinguishability (`11.1`): Leader 1's local observation
--      cannot distinguish `pause = 0` from an async GC/network pause (`pause = 500`).
--   2. Break Team A's assumption for EVERY finite `safetyMargin` (`11.2`).
--   3. Specify & verify Monotonic Storage Epoch Fencing (`11.3` – `11.11`), proving
--      delayed zombie-leader writes are deterministically rejected with `.staleEpoch`
--      and can NEVER overwrite newer-epoch storage state!
--   4. Run a constructive TCB witness audit (`11.12`).

structure LeaseWorld where
  localClock   : Nat
  safetyMargin : Nat
  leaseExpiry  : Nat
  asyncPause   : Nat
  deriving DecidableEq, Repr

/-- What Leader 1 can actually observe locally BEFORE putting the write on the wire:
    `asyncPause` (GC pause / TCP retransmit / VM live-migration stall) is INVISIBLE! -/
structure LeaderObs where
  localClock   : Nat
  safetyMargin : Nat
  leaseExpiry  : Nat
  deriving DecidableEq, Repr

def observeLeader (w : LeaseWorld) : LeaderObs :=
  { localClock   := w.localClock
    safetyMargin := w.safetyMargin
    leaseExpiry  := w.leaseExpiry }

def writeArrivalTime (w : LeaseWorld) : Nat :=
  w.localClock + w.asyncPause

def applyUnfencedWrite (_currentDiskVal newVal : Nat) : Nat :=
  newVal

/-- EXERCISE 11.1: Epistemic Pause Indistinguishability (`epistemic_pause_indistinguishable`).
For ANY `now margin expiry : Nat` passing the local lease check `now + margin < expiry`,
exhibit two worlds `wSafe` and `wZombie` that look IDENTICAL to EVERY local leader policy
`policy : LeaderObs → Bool`, yet `wSafe` arrives before `expiry` while `wZombie` arrives
strictly AFTER `expiry`! -/
theorem epistemic_pause_indistinguishable (now margin expiry : Nat)
    (hCheck : now + margin < expiry) :
    ∃ wSafe wZombie : LeaseWorld,
      observeLeader wSafe = observeLeader wZombie ∧
      (∀ policy : LeaderObs → Bool,
        policy (observeLeader wSafe) = policy (observeLeader wZombie)) ∧
      writeArrivalTime wSafe < expiry ∧
      expiry < writeArrivalTime wZombie := by
  sorry

/-- EXERCISE 11.2: Unfenced Lease Corruption for EVERY Finite Margin (`unfenced_lease_corrupts`).
Prove that NO finite `safetyMargin : Nat` can save an unfenced storage server: for every
`safetyMargin`, there is a `LeaseWorld` passing `localClock + safetyMargin < leaseExpiry`
whose delayed write arrives after `leaseExpiry` and overwrites Leader 2's `leader2Val`
with `zombieVal ≠ leader2Val`! -/
theorem unfenced_lease_corrupts (safetyMargin zombieVal leader2Val : Nat)
    (hDiff : zombieVal ≠ leader2Val) :
    ∃ w : LeaseWorld,
      w.safetyMargin = safetyMargin ∧
      w.localClock + w.safetyMargin < w.leaseExpiry ∧
      w.leaseExpiry < writeArrivalTime w ∧
      applyUnfencedWrite leader2Val zombieVal ≠ leader2Val := by
  sorry

-- --- Monotonic Storage Epoch Fencing Specification & Implementation ---

@[ext]
structure FencedDisk where
  promisedEpoch  : Nat
  lastWriteEpoch : Nat
  storedVal      : Nat
  deriving DecidableEq, Repr

inductive FencedOp : Type where
  | sealEpoch (newEpoch : Nat)                : FencedOp
  | write     (reqEpoch : Nat) (newVal : Nat) : FencedOp
  deriving DecidableEq, Repr

inductive FenceErr : Type where
  | staleEpoch (attemptedEpoch promisedEpoch : Nat) : FenceErr
  deriving DecidableEq, Repr

instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | Except.error e₁, Except.error e₂ =>
    if h : e₁ = e₂ then isTrue (by rw [h]) else isFalse (by intro heq; injection heq; contradiction)
  | Except.ok x₁, Except.ok x₂ =>
    if h : x₁ = x₂ then isTrue (by rw [h]) else isFalse (by intro heq; injection heq; contradiction)
  | Except.error _, Except.ok _ => isFalse (fun h => nomatch h)
  | Except.ok _, Except.error _ => isFalse (fun h => nomatch h)

def initFencedDisk (initVal : Nat) : FencedDisk :=
  { promisedEpoch := 0, lastWriteEpoch := 0, storedVal := initVal }

def FencedDiskInv (d : FencedDisk) : Prop :=
  d.lastWriteEpoch ≤ d.promisedEpoch

/-- Priceless relational specification of a storage node with monotonic epoch fencing. -/
inductive FencedStep : FencedDisk → FencedOp → FencedDisk → Prop where
  | sealEpoch (d : FencedDisk) (newEpoch : Nat)
      (hSeal : d.promisedEpoch ≤ newEpoch) :
      FencedStep d (FencedOp.sealEpoch newEpoch)
        { d with promisedEpoch := newEpoch }
  | write (d : FencedDisk) (reqEpoch newVal : Nat)
      (hFence : d.promisedEpoch ≤ reqEpoch) :
      FencedStep d (FencedOp.write reqEpoch newVal)
        { promisedEpoch  := reqEpoch
          lastWriteEpoch := reqEpoch
          storedVal      := newVal }

/-- Executable storage-node transition with explicit `FenceErr` rejection payloads. -/
def execFencedStep (d : FencedDisk) (op : FencedOp) : Except FenceErr FencedDisk :=
  match op with
  | FencedOp.sealEpoch newEpoch =>
    if d.promisedEpoch ≤ newEpoch then
      Except.ok { d with promisedEpoch := newEpoch }
    else
      Except.error (FenceErr.staleEpoch newEpoch d.promisedEpoch)
  | FencedOp.write reqEpoch newVal =>
    if d.promisedEpoch ≤ reqEpoch then
      Except.ok { promisedEpoch := reqEpoch, lastWriteEpoch := reqEpoch, storedVal := newVal }
    else
      Except.error (FenceErr.staleEpoch reqEpoch d.promisedEpoch)

/-- State-preserving error handler on the storage node: rejected operations leave disk untouched. -/
def applyFencedOrKeep (d : FencedDisk) (op : FencedOp) : FencedDisk :=
  match execFencedStep d op with
  | Except.ok d'    => d'
  | Except.error _  => d

/-- EXERCISE 11.3: `FencedStep` is deterministic (`fencedStep_deterministic`). -/
theorem fencedStep_deterministic : Deterministic FencedStep := by
  sorry

/-- EXERCISE 11.4: Two-way soundness & completeness for `.ok` (`execFencedStep_ok_iff`). -/
theorem execFencedStep_ok_iff (d d' : FencedDisk) (op : FencedOp) :
    execFencedStep d op = Except.ok d' ↔ FencedStep d op d' := by
  sorry

/-- EXERCISE 11.5: Exact `.staleEpoch` error specification (`execFencedStep_stale_write_iff`). -/
theorem execFencedStep_stale_write_iff (d : FencedDisk) (reqEpoch newVal : Nat) :
    execFencedStep d (FencedOp.write reqEpoch newVal) =
      Except.error (FenceErr.staleEpoch reqEpoch d.promisedEpoch) ↔
    reqEpoch < d.promisedEpoch := by
  sorry

/-- EXERCISE 11.6: Single-step monotonicity of `promisedEpoch` (`fencedStep_promised_mono`). -/
theorem fencedStep_promised_mono (d d' : FencedDisk) (op : FencedOp)
    (hStep : FencedStep d op d') :
    d.promisedEpoch ≤ d'.promisedEpoch := by
  sorry

/-- EXERCISE 11.7: Multi-step monotonicity of `promisedEpoch` across `execTraceExcept` (`fencedTrace_promised_mono`).
Once a storage node promises epoch `E`, NO sequence of accepted operations can ever
lower `promisedEpoch` below `E`! -/
theorem fencedTrace_promised_mono (d₀ dFinal : FencedDisk) (ops : List FencedOp)
    (hRun : execTraceExcept execFencedStep d₀ ops = Except.ok dFinal) :
    d₀.promisedEpoch ≤ dFinal.promisedEpoch := by
  sorry

/-- EXERCISE 11.8: Inductive invariant preservation (`fencedStep_preserves_inv`). -/
theorem fencedStep_preserves_inv (d d' : FencedDisk) (op : FencedOp)
    (hInv : FencedDiskInv d) (hStep : FencedStep d op d') :
    FencedDiskInv d' := by
  sorry

/-- EXERCISE 11.9: Zombie leader write impossibility (`zombie_leader_write_impossible`).
Any write carrying `zombieEpoch < d.promisedEpoch` has ZERO valid `FencedStep` targets! -/
theorem zombie_leader_write_impossible (d : FencedDisk) (zombieEpoch zombieVal : Nat)
    (hStale : zombieEpoch < d.promisedEpoch) :
    ¬∃ d', FencedStep d (FencedOp.write zombieEpoch zombieVal) d' := by
  sorry

/-- EXERCISE 11.10: End-to-end zombie write immunity (`applyFencedOrKeep_zombie_noop`).
Once Leader 2 has advanced `d.promisedEpoch` to at least `leader2Epoch`, ANY delayed
write from Zombie Leader 1 (`zombieEpoch < leader2Epoch`) is a complete state no-op
under `applyFencedOrKeep`, leaving `d.storedVal` untouched! -/
theorem applyFencedOrKeep_zombie_noop (d : FencedDisk)
    (zombieEpoch leader2Epoch zombieVal : Nat)
    (hSealed : leader2Epoch ≤ d.promisedEpoch)
    (hZombie : zombieEpoch < leader2Epoch) :
    applyFencedOrKeep d (FencedOp.write zombieEpoch zombieVal) = d := by
  sorry

/-- EXERCISE 11.11: Split-brain post-mortem replay via pure-kernel `decide` (`split_brain_fenced_audit_decide`).
Replay the exact split-brain scenario in the Lean kernel:
  1. Leader 1 (epoch 1) writes `100`.
  2. Leader 2 seals epoch 2 and writes `200`.
  3. Zombie Leader 1's delayed epoch-1 write of `999` arrives!
Verify via `decide` that `execFencedStep` rejects step 3 with `.staleEpoch 1 2` AND
`List.foldl applyFencedOrKeep` preserves `storedVal = 200`! -/
theorem split_brain_fenced_audit_decide :
    [ FencedOp.write 1 100,
      FencedOp.sealEpoch 2,
      FencedOp.write 2 200,
      FencedOp.write 1 999 ].foldl applyFencedOrKeep (initFencedDisk 0) =
      { promisedEpoch := 2, lastWriteEpoch := 2, storedVal := 200 } ∧
    execTraceExcept execFencedStep (initFencedDisk 0)
      [ FencedOp.write 1 100,
        FencedOp.sealEpoch 2,
        FencedOp.write 2 200,
        FencedOp.write 1 999 ] =
      Except.error (FenceErr.staleEpoch 1 2) := by
  sorry

/-- Helper: Constructive minimum fencing epoch calculator using `findBoundedWitness`
    (ZERO `Classical.choice`!). Note: works directly via `findBoundedWitness` +
    `findBoundedWitness_isSome_of_exists`! -/
def minimalFencingEpochForZombie (zombieEpoch : Nat) :
    { e : Nat // e ≤ zombieEpoch + 1 ∧ zombieEpoch < e } :=
  match hOpt : findBoundedWitness (fun e => zombieEpoch < e) (zombieEpoch + 1) with
  | some w => w
  | none =>
    False.elim (by
      obtain ⟨w, hw⟩ := findBoundedWitness_isSome_of_exists (P := fun e => zombieEpoch < e)
        (zombieEpoch + 1) ⟨zombieEpoch + 1, ⟨Nat.le_refl _, by omega⟩⟩
      rw [hOpt] at hw
      nomatch hw)

/-- EXERCISE 11.12: Constructive minimum fencing epoch audit (`minimalFencingEpochForZombie_eq`).
Prove that `minimalFencingEpochForZombie zombieEpoch` computes `zombieEpoch + 1`!
(After solving, uncomment or run interactively:
  `#print axioms minimalFencingEpochForZombie_eq`
  `#print axioms split_brain_fenced_audit_decide`
  `#print axioms canary_node_lemma`
to inspect your Trusted Computing Base difference firsthand!) -/
theorem minimalFencingEpochForZombie_eq (zombieEpoch : Nat) :
    (minimalFencingEpochForZombie zombieEpoch).val = zombieEpoch + 1 := by
  sorry

end SpecAndReflectionDrills
```[cite: 1]
