/-!

**Structure (120 Exercises across 8 Parts):**
- **Part 1 (`1.1–1.16`):** Distributed Node Maps (`NodeMap`) & Heterogeneous Dependent Stores (`DepStore`)
- **Part 2 (`2.1–2.16`):** Ordered Queues, Write-Ahead Logs (`WAL`), `List.Pairwise` & `splitLast?`
- **Part 3 (`3.1–3.15`):** Predicate Sets (`MySet α`) & Partial Cluster Agreement (`EqOn`)
- **Part 4 (`4.1–4.16`):** Finite Vote Counting & The Three Quorum Intersection Laws (Majority, R+W>N, Byzantine)
- **Part 5 (`5.1–5.15`):** Asynchronous Network Mediums — Duplicating `WireSet` vs. Exact `MsgBag` & Commutativity
- **Part 6 (`6.1–6.14`):** Epistemic Boundaries, Observational Indistinguishability & Partition Split-Brain
- **Part 7 (`7.1–7.14`):** Auditing Hidden Engineering Assumptions (Per-IP Limits, Static Timeouts, TCP RST, Sloppy Quorums)
- **Part 8 (`8.1–8.14`):** Specification Clinic — Non-Vacuity, Deadlock Audits & Replicated Config Store Capstone
-/

namespace DistributedSystemsPatterns

-- ============================================================================
-- PART 1: DISTRIBUTED NODE MAPS & HETEROGENEOUS DEPENDENT STORES
-- Source after drilling: `Cslib/Languages/Mech/Common/GlobalStore.lean`
-- ============================================================================

/-- A total per-node state map (`Pid → State`). -/
abbrev NodeMap (Pid S : Type) := Pid → S

/-- Point update on a distributed node map. -/
def updateNode {Pid S : Type} [DecidableEq Pid] (m : NodeMap Pid S) (p : Pid) (v : S) : NodeMap Pid S :=
  fun q => if q = p then v else m q

/-- EXERCISE 1.1: Read-over-write at the same node (`self`). -/
@[simp]
theorem updateNode_self {Pid S : Type} [DecidableEq Pid] (m : NodeMap Pid S) (p : Pid) (v : S) :
  updateNode m p v p = v := by
    unfold updateNode
    by_cases p = p <;> simp only [↓reduceIte]

/-- EXERCISE 1.2: Read-over-write at a different node (`ne`). -/
theorem updateNode_ne {Pid S : Type} [DecidableEq Pid] (m : NodeMap Pid S) {p q : Pid} (v : S) (hne : q ≠ p) : updateNode m p v q = m q := by
  unfold updateNode
  simp only [hne, ↓reduceIte]

/-- EXERCISE 1.3: Writing back the node's current value is a no-op. -/
theorem updateNode_same {Pid S : Type} [DecidableEq Pid] (m : NodeMap Pid S) (p : Pid) :
  updateNode m p (m p) = m := by
    unfold updateNode
    funext q
    by_cases h: q = p <;> simp only [h, ↓reduceIte]

/-- EXERCISE 1.4: Shadowing — a second write to the same node completely overwrites the first. -/
theorem updateNode_overwrite {Pid S : Type} [DecidableEq Pid] (m : NodeMap Pid S) (p : Pid) (v1 v2 : S) : updateNode (updateNode m p v1) p v2 = updateNode m p v2 := by
   unfold updateNode
   funext q
   by_cases h: q = p <;> simp only [h, ↓reduceIte]

/-- EXERCISE 1.5: Commutativity of writes to distinct nodes (`p1 ≠ p2`). -/
theorem updateNode_comm {Pid S : Type} [DecidableEq Pid] (m : NodeMap Pid S)
  {p1 p2 : Pid} (hne : p1 ≠ p2) (v1 v2 : S) :
  updateNode (updateNode m p1 v1) p2 v2 = updateNode (updateNode m p2 v2) p1 v1 := by
    unfold updateNode
    funext q
    by_cases h1: q = p2
    · simp only [h1, ↓reduceIte, right_eq_ite_iff]
      by_cases h2: q = p1
      · suffices h: p1 = p2 by
          contradiction
        grind only
      · intro h1
        suffices h: p1 = p2 by
          contradiction
        grind only
    · simp only [h1, ↓reduceIte]

/-- Apply a batch of `(Pid, S)` updates left-to-right. -/
def updateBatch {Pid S : Type} [DecidableEq Pid] (m : NodeMap Pid S) : List (Pid × S) → NodeMap Pid S
  | []            => m
  | (p, v) :: ops => updateBatch (updateNode m p v) ops

/-- EXERCISE 1.6: Batch composition — `updateBatch m (ops1 ++ ops2) = updateBatch (updateBatch m ops1) ops2`.
Hint: `induction ops1 generalizing m`. -/
theorem updateBatch_append {Pid S : Type} [DecidableEq Pid] (m : NodeMap Pid S)
    (ops1 ops2 : List (Pid × S)) :
    updateBatch m (ops1 ++ ops2) = updateBatch (updateBatch m ops1) ops2 := by
  induction ops1 generalizing m with
  | nil =>
    simp only [List.nil_append, updateBatch]
  | cons head tail ih =>
    let m' := updateNode m head.fst head.snd
    exact ih (m')

/-- EXERCISE 1.7: Frame lemma — if node `q` does not appear as a target in `ops`, its state is unchanged. -/
theorem updateBatch_preserves_untouched {Pid S : Type} [DecidableEq Pid] (m : NodeMap Pid S)
    (ops : List (Pid × S)) (q : Pid) (hNotIn : ∀ p v, (p, v) ∈ ops → q ≠ p) : updateBatch m ops q = m q := by
  -- have hNotIn' := hNotIn  p s (List.Mem.head l)
  induction ops generalizing m with
  | nil  =>
    simp only [updateBatch]
  | cons head tail ih =>
    have hNotIn' := hNotIn (head.fst) (head.snd) (List.Mem.head tail)
    have h: ∀ (p : Pid) (v : S), (p, v) ∈ tail → q ≠ p := by
          intro p v h
          apply hNotIn (v := v)
          · exact List.mem_cons_of_mem head h

    have ih'    := ih (updateNode m head.fst head.snd) h
    unfold updateBatch
    rw [ih']
    unfold updateNode
    split
    · contradiction
    · rfl

/-!
```markdown
### FIELD NOTES — Tail-Recursive State Transitions (`foldl` / Accumulator Pattern)

Functions like `updateBatch` and `addMsgs` mutate their accumulator on the way **down**
(`f state (x :: xs) = f (step state x) xs`), unlike standard `foldr` recursion.

**4-Point Pre-Flight Checklist:**
1. **`induction` first, `unfold` second.** Never `unfold` + `split` before inducting—peeling
   off one element early locks your `ih` to a specific mutated state instead of an arbitrary one.
2. **Generalize every moving argument.** Put every parameter that changes in the recursive call
   into `generalizing ...` (e.g., `induction ops generalizing m`).
3. **Destructure pairs in the branch header & feed the NEXT state to `ih`.**
   Use `| cons ⟨p, v⟩ tail ih =>` so pattern matches reduce cleanly, then instantiate `ih` with
   `updateNode m p v` (not `m`).
4. **`let` for data, `have` for `Prop`.** If you name the next state (`m'`), use `let`
   (transparent to the kernel), not `have` (erases the definition).

**Frame-Lemma Warning:** Never drop an evaluation point (`q`) via `suffices` or `congr`.
Check whether global equality (`f = g`) still holds at the *modified* key `p` before trying it.
```
-/

/-- EXERCISE 1.7a (Contrast Drill — Know when NOT to induct):
A literal 1-element batch needs no induction at all. Keep this handy for `1.8`. -/
theorem updateBatch_single {Pid S : Type} [DecidableEq Pid] (m : NodeMap Pid S) (p : Pid) (v : S) :
  updateBatch m [(p, v)] = updateNode m p v := by
    unfold updateBatch
    exact List.map_inj.mp (rfl: List.map (updateBatch (updateNode m p v) []) = List.map (updateNode m p v))

theorem updateBatch_single_alternate {Pid S : Type} [DecidableEq Pid] (m : NodeMap Pid S) (p : Pid) (v : S) :
  updateBatch m [(p, v)] = updateNode m p v := by
    unfold updateBatch
    unfold updateBatch
    rfl

theorem updateBatch_single_alternate_2 {Pid S : Type} [DecidableEq Pid] (m : NodeMap Pid S) (p : Pid) (v : S) :
  updateBatch m [(p, v)] = updateNode m p v := by
    grind only [updateBatch]

/-- EXERCISE 1.7b (Dual-State Generalization):
If two maps already agree at `q`, running the SAME batch `ops` on both preserves agreement at `q`
(even if `ops` overwrites `q`!).
Target skill: BOTH `m1` and `m2` move on every step — generalize both and pass both next states to `ih`. -/
theorem updateBatch_local_eq {Pid S : Type} [DecidableEq Pid]
  (m1 m2 : NodeMap Pid S) (ops : List (Pid × S)) (q : Pid)
  (hEq : m1 q = m2 q) :
  updateBatch m1 ops q = updateBatch m2 ops q := by
    induction ops generalizing m1 m2 with
    | nil =>
      simpa only [updateBatch]
    | cons head tail ih =>
      rcases head with ⟨p, v⟩
      unfold updateBatch
      unfold updateNode
      unfold updateBatch
      split
      · simp_all
      · exact ih (updateNode m1 p v) (updateNode m2 p v) (by grind only [updateNode])

/-- EXERCISE 1.7c (Next-State Rewriting + Splitting `∈`):
If `p` is never written by `ops`, writing `(p, v)` BEFORE `ops` equals writing `(p, v)` AFTER `ops`.
Target skill: `induction ops generalizing m`, split `hNotIn` into head + tail, bind the next map
with `let` (not `have`!), and reuse `1.5` (`updateNode_comm`).
Pid S : Type
inst✝ : DecidableEq Pid
m : NodeMap Pid S
p1 p2 : Pid
hne : p1 ≠ p2
v1 v2 : S
⊢ updateNode (updateNode m p1 v1) p2 v2 = updateNode (updateNode m p2 v2) p1 v1
-/
theorem updateBatch_disjoint_comm {Pid S : Type} [DecidableEq Pid]
  (m : NodeMap Pid S) (ops : List (Pid × S)) (p : Pid) (v : S)
  (hNotIn : ∀ p' v', (p', v') ∈ ops → p ≠ p') :
  updateBatch (updateNode m p v) ops = updateNode (updateBatch m ops) p v := by
    induction ops generalizing m with
    | nil =>
      change updateBatch (updateNode m p v) [] = updateNode m p v
      change updateNode m p v = updateNode m p v
      rfl
    | cons head tail ih =>
      rcases head with ⟨p', v'⟩
      have hNotIn': p ≠ p' := by
        apply hNotIn (v' := v')
        · exact List.mem_cons_self
      dsimp only [updateBatch]
      have h2: updateNode (updateNode m p v) p' v' = updateNode (updateNode m p' v') p v := by
        suffices ((p', v') ∈ tail → p ≠ p') by
          grind only [updateNode]
        intro _
        assumption
      rw [h2]
      let m' := (updateNode m p' v')
      change updateBatch (updateNode m' p v) tail = updateNode (updateBatch m' tail) p v
      have: updateBatch (updateNode m' p v) tail =
            updateNode (updateBatch m' tail) p v := by
              apply ih
              · intro p'' v'' h3
                exact hNotIn p'' v'' (List.Mem.tail (p', v') h3)
      rw [this]


/-- EXERCISE 1.7d (Shadowed Initial Write — Branching inside Accumulator Induction):
If `ops` writes to `p` at least once, an initial write `(p, v1)` before `ops` is completely erased.
Target skill: after `| cons ⟨p', v'⟩ tail ih =>`, case-split on `p = p'`; one branch closes
immediately via `1.4` (`updateNode_overwrite`), the other shifts the write past `p'` via `1.5`
and calls `ih` on the next state. -/
theorem updateBatch_shadowed_init {Pid S : Type} [DecidableEq Pid]
    (m : NodeMap Pid S) (ops : List (Pid × S)) (p : Pid) (v1 : S)
    (hIn : ∃ v2, (p, v2) ∈ ops) :
    updateBatch (updateNode m p v1) ops = updateBatch m ops := by
  sorry

/-- EXERCISE 1.7e (Anti-Pattern Audit — Why dropping `q` in a frame lemma is unprovable):
Exhibit a concrete counterexample proving that `q` being untouched in `ops` does NOT imply
global equality `updateBatch m ops = m`. -/
theorem updateBatch_not_global_noop :
    ∃ (m : NodeMap Nat Nat) (ops : List (Nat × Nat)) (q : Nat),
      (∀ p v, (p, v) ∈ ops → q ≠ p) ∧ updateBatch m ops ≠ m := by
  sorry

/-- EXERCISE 1.8: Last-write-wins — appending `(p, v)` at the end of a batch sets `p` to `v`. -/
theorem updateBatch_snoc_self {Pid S : Type} [DecidableEq Pid] (m : NodeMap Pid S)
    (ops : List (Pid × S)) (p : Pid) (v : S) :
    updateBatch m (ops ++ [(p, v)]) p = v := by
  sorry

/-- Transform every node's state uniformly via `f : S → T`. -/
def mapNodes {Pid S T : Type} (f : S → T) (m : NodeMap Pid S) : NodeMap Pid T :=
  fun p => f (m p)

/-- EXERCISE 1.9: `mapNodes` commutes with `updateNode`. -/
theorem mapNodes_updateNode {Pid S T : Type} [DecidableEq Pid] (f : S → T)
    (m : NodeMap Pid S) (p : Pid) (v : S) :
    mapNodes f (updateNode m p v) = updateNode (mapNodes f m) p (f v) := by
  sorry

/-- EXERCISE 1.10: `mapNodes` preserves composition (`mapNodes g (mapNodes f m) = mapNodes (g ∘ f) m`). -/
theorem mapNodes_comp {Pid S T U : Type} (g : T → U) (f : S → T) (m : NodeMap Pid S) :
    mapNodes g (mapNodes f m) = mapNodes (fun x => g (f x)) m := by
  sorry

/-- EXERCISE 1.11: Invariant preservation under `updateNode`: if `P` holds at every node and `P v`,
then `P` holds everywhere after `updateNode m p v`. -/
theorem forall_updateNode {Pid S : Type} [DecidableEq Pid] (P : S → Prop)
    (m : NodeMap Pid S) (p : Pid) (v : S)
    (hm : ∀ q, P (m q)) (hv : P v) :
    ∀ q, P (updateNode m p v q) := by
  sorry

/-- EXERCISE 1.11a (Lifting `1.9` to Batches):
Mapping `f` over a batch-updated map equals mapping `f` over the initial map and over every
written value in `ops`.
Target skill: `generalizing m` + rewrite with `mapNodes_updateNode` (`1.9`). -/
theorem mapNodes_updateBatch {Pid S T : Type} [DecidableEq Pid] (f : S → T)
    (m : NodeMap Pid S) (ops : List (Pid × S)) :
    mapNodes f (updateBatch m ops) =
    updateBatch (mapNodes f m) (ops.map (fun kv => (kv.1, f kv.2))) := by
  sorry

/-- EXERCISE 1.11b (Lifting `1.11` to Batches):
If invariant `P` holds across `m` and holds for every value in `ops`, then `P` holds across
`updateBatch m ops`.
Target skill: `generalizing m` + feed `forall_updateNode` (`1.11`) as the new invariant proof to `ih`. -/
theorem updateBatch_preserves_inv {Pid S : Type} [DecidableEq Pid] (P : S → Prop)
    (m : NodeMap Pid S) (ops : List (Pid × S))
    (hm : ∀ q, P (m q)) (hops : ∀ p v, (p, v) ∈ ops → P v) :
    ∀ q, P (updateBatch m ops q) := by
  sorry

/-- EXERCISE 1.12: Existential witness survival: if `∃ q, q ≠ p ∧ P (m q)`, updating `p`
cannot destroy that witness. -/
theorem exists_updateNode_of_ne {Pid S : Type} [DecidableEq Pid] (P : S → Prop)
    (m : NodeMap Pid S) (p : Pid) (v : S)
    (hEx : ∃ q, q ≠ p ∧ P (m q)) :
    ∃ q, P (updateNode m p v q) := by
  sorry

/-- Heterogeneous dependent store (`Cslib.Languages.Mech.Common.GlobalStore` style):
each key `k : K` can store a value of its own type `Ty k`. -/
abbrev DepStore (K : Type) (Ty : K → Type) := (k : K) → Ty k

def updateDep {K : Type} {Ty : K → Type} [DecidableEq K]
    (st : DepStore K Ty) (k : K) (v : Ty k) : DepStore K Ty :=
  fun k' => if h : k' = k then h ▸ v else st k'

/-- EXERCISE 1.13: Dependent store read-over-write (`self`). -/
@[simp]
theorem updateDep_self {K : Type} {Ty : K → Type} [DecidableEq K]
    (st : DepStore K Ty) (k : K) (v : Ty k) :
    updateDep st k v k = v := by
  sorry

/-- EXERCISE 1.14: Dependent store read-over-write (`ne`). -/
theorem updateDep_ne {K : Type} {Ty : K → Type} [DecidableEq K]
    (st : DepStore K Ty) {k k' : K} (v : Ty k) (hne : k' ≠ k) :
    updateDep st k v k' = st k' := by
  sorry

/-- EXERCISE 1.15: Dependent store overwrite shadowing. -/
theorem updateDep_overwrite {K : Type} {Ty : K → Type} [DecidableEq K]
    (st : DepStore K Ty) (k : K) (v1 v2 : Ty k) :
    updateDep (updateDep st k v1) k v2 = updateDep st k v2 := by
  sorry

/-- EXERCISE 1.16: Dependent store commutativity (`Store.subst_comm_of_ne` in `Cslib.Mech`). -/
theorem updateDep_comm {K : Type} {Ty : K → Type} [DecidableEq K]
    (st : DepStore K Ty) {k1 k2 : K} (hne : k1 ≠ k2) (v1 : Ty k1) (v2 : Ty k2) :
    updateDep (updateDep st k1 v1) k2 v2 = updateDep (updateDep st k2 v2) k1 v1 := by
  sorry

-- ============================================================================
-- PART 2: ORDERED QUEUES, WRITE-AHEAD LOGS, `List.Pairwise` & `splitLast?`
-- Source after drilling: `MetastableByDesign/Defense/ProtectedServer.lean`
-- ============================================================================

/-- EXERCISE 2.1: `List.Pairwise R (l ++ [x])` iff `Pairwise R l` and every element of `l` relates to `x`. -/
theorem pairwise_snoc {α : Type} {R : α → α → Prop} {l : List α} {x : α} :
    List.Pairwise R (l ++ [x]) ↔ List.Pairwise R l ∧ ∀ y ∈ l, R y x := by
  sorry

/-- EXERCISE 2.2: `List.Pairwise R (l1 ++ l2)` iff both halves are pairwise and all cross-pairs relate. -/
theorem pairwise_append {α : Type} {R : α → α → Prop} {l1 l2 : List α} :
    List.Pairwise R (l1 ++ l2) ↔
      List.Pairwise R l1 ∧ List.Pairwise R l2 ∧ ∀ x ∈ l1, ∀ y ∈ l2, R x y := by
  sorry

/-- EXERCISE 2.3: Every prefix (`List.take n l`) of a `Pairwise` list is `Pairwise`. -/
theorem pairwise_take {α : Type} {R : α → α → Prop} {l : List α} (n : Nat)
    (h : List.Pairwise R l) :
    List.Pairwise R (l.take n) := by
  sorry

/-- EXERCISE 2.4: Every suffix (`List.drop n l`) of a `Pairwise` list is `Pairwise`. -/
theorem pairwise_drop {α : Type} {R : α → α → Prop} {l : List α} (n : Nat)
    (h : List.Pairwise R l) :
    List.Pairwise R (l.drop n) := by
  sorry

/-- EXERCISE 2.5: Filtering a `Pairwise` list preserves `Pairwise`. -/
theorem pairwise_filter {α : Type} {R : α → α → Prop} (p : α → Bool) {l : List α}
    (h : List.Pairwise R l) :
    List.Pairwise R (l.filter p) := by
  sorry

/-- EXERCISE 2.6: Mapping a relation-preserving function `f` over a `Pairwise` list preserves `Pairwise`. -/
theorem pairwise_map {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hf : ∀ x y, R x y → S (f x) (f y)) {l : List α} (h : List.Pairwise R l) :
    List.Pairwise S (l.map f) := by
  sorry

/-- A Write-Ahead Log entry carrying a consensus term, sequence index, and payload. -/
structure WALEntry where
  term    : Nat
  payload : Nat
  deriving DecidableEq, Repr

/-- Monotonic-term WAL invariant: terms never decrease along the log. -/
def WALMonotonic (log : List WALEntry) : Prop :=
  List.Pairwise (fun a b => a.term ≤ b.term) log

/-- EXERCISE 2.7: Appending an entry whose term is ≥ every existing entry preserves `WALMonotonic`. -/
theorem wal_append_preserves_mono (log : List WALEntry) (e : WALEntry)
    (hMono : WALMonotonic log) (hGe : ∀ x ∈ log, x.term ≤ e.term) :
    WALMonotonic (log ++ [e]) := by
  sorry

/-- EXERCISE 2.8: Truncating uncommitted suffix entries (`log.take commitLen`) preserves `WALMonotonic`. -/
theorem wal_truncate_preserves_mono (log : List WALEntry) (commitLen : Nat)
    (hMono : WALMonotonic log) :
    WALMonotonic (log.take commitLen) := by
  sorry

/-- EXERCISE 2.9: Updating payloads (metadata rewrite) without changing `.term` preserves `WALMonotonic`. -/
theorem wal_retag_preserves_mono (log : List WALEntry) (f : Nat → Nat)
    (hMono : WALMonotonic log) :
    WALMonotonic (log.map (fun e => { e with payload := f e.payload })) := by
  sorry

/-- EXERCISE 2.10: In a non-empty `WALMonotonic` log `e :: rest`, the head has minimum term among all entries. -/
theorem wal_head_le_all (e : WALEntry) (rest : List WALEntry)
    (hMono : WALMonotonic (e :: rest)) :
    ∀ x ∈ e :: rest, e.term ≤ x.term := by
  sorry

/-- EXERCISE 2.11: In a `WALMonotonic` log `l1 ++ [e]`, the last entry `e` has maximum term among all entries. -/
theorem wal_last_ge_all (l1 : List WALEntry) (e : WALEntry)
    (hMono : WALMonotonic (l1 ++ [e])) :
    ∀ x ∈ l1 ++ [e], x.term ≤ e.term := by
  sorry

/-- Split off the last element of a list (for dual FIFO/LIFO deques in `MetastableByDesign`). -/
def splitLast? {α : Type} : List α → Option (List α × α)
  | []      => none
  | [x]     => some ([], x)
  | x :: xs =>
    match splitLast? xs with
    | none          => none
    | some (init, y) => some (x :: init, y)

/-- EXERCISE 2.12: `splitLast? l = none ↔ l = []`. -/
theorem splitLast?_eq_none_iff {α : Type} (l : List α) :
    splitLast? l = none ↔ l = [] := by
  sorry

/-- EXERCISE 2.13: Soundness of `splitLast?`: `splitLast? l = some (init, last) → l = init ++ [last]`. -/
theorem splitLast?_sound {α : Type} (l init : List α) (last : α)
    (h : splitLast? l = some (init, last)) :
    l = init ++ [last] := by
  sorry

/-- EXERCISE 2.14: Completeness of `splitLast?`: `splitLast? (init ++ [last]) = some (init, last)`. -/
theorem splitLast?_snoc {α : Type} (init : List α) (last : α) :
    splitLast? (init ++ [last]) = some (init, last) := by
  sorry

/-- EXERCISE 2.15: Length law for `splitLast?`: popping the back strictly decreases length by 1. -/
theorem splitLast?_length {α : Type} {l init : List α} {last : α}
    (h : splitLast? l = some (init, last)) :
    l.length = init.length + 1 := by
  sorry

/-- EXERCISE 2.16: LIFO dequeue (`splitLast?`) preserves `List.Pairwise R` AND guarantees
every remaining element relates to `last` (used in `MetastableByDesign` CoDel + Adaptive LIFO!). -/
theorem splitLast?_preserves_pairwise {α : Type} {R : α → α → Prop} {l init : List α} {last : α}
    (hPair : List.Pairwise R l) (hSplit : splitLast? l = some (init, last)) :
    List.Pairwise R init ∧ ∀ x ∈ init, R x last := by
  sorry

-- ============================================================================
-- PART 3: PREDICATE SETS (`MySet α`) & PARTIAL CLUSTER AGREEMENT (`EqOn`)
-- Source after drilling: `Cslib/Computability/Distributed/FLP/CanReachVia.lean`
-- ============================================================================

/-- Pure predicate set (no Mathlib required). -/
abbrev MySet (α : Type) := α → Prop

namespace MySet
def mem {α : Type} (x : α) (s : MySet α) : Prop := s x
def empty {α : Type} : MySet α := fun _ => False
def univ {α : Type} : MySet α := fun _ => True
def subset {α : Type} (s t : MySet α) : Prop := ∀ x, s x → t x
def union {α : Type} (s t : MySet α) : MySet α := fun x => s x ∨ t x
def inter {α : Type} (s t : MySet α) : MySet α := fun x => s x ∧ t x
def compl {α : Type} (s : MySet α) : MySet α := fun x => ¬ s x
def diff {α : Type} (s t : MySet α) : MySet α := fun x => s x ∧ ¬ t x
def image {α β : Type} (f : α → β) (s : MySet α) : MySet β := fun y => ∃ x, s x ∧ f x = y
def preimage {α β : Type} (f : α → β) (t : MySet β) : MySet α := fun x => t (f x)

/-- EXERCISE 3.1: Set extensionality (`s = t ↔ ∀ x, s x ↔ t x`). -/
theorem ext {α : Type} {s t : MySet α} (h : ∀ x, s x ↔ t x) : s = t := by
  sorry

/-- EXERCISE 3.2: Subset antisymmetry (`subset s t → subset t s → s = t`). -/
theorem subset_antisymm {α : Type} {s t : MySet α} (h1 : subset s t) (h2 : subset t s) :
    s = t := by
  sorry

/-- EXERCISE 3.3: Intersection distributes over union (`s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u)`). -/
theorem inter_union_distrib {α : Type} (s t u : MySet α) :
    inter s (union t u) = union (inter s t) (inter s u) := by
  sorry

/-- EXERCISE 3.4: Constructive De Morgan law: `(s ∪ t)ᶜ = sᶜ ∩ tᶜ`. -/
theorem compl_union {α : Type} (s t : MySet α) :
    compl (union s t) = inter (compl s) (compl t) := by
  sorry

/-- EXERCISE 3.5: Classical De Morgan law: `(s ∩ t)ᶜ = sᶜ ∪ tᶜ`. -/
theorem compl_inter {α : Type} (s t : MySet α) :
    compl (inter s t) = union (compl s) (compl t) := by
  sorry

/-- EXERCISE 3.6: Set difference equals intersection with complement (`s \ t = s ∩ tᶜ`). -/
theorem diff_eq_inter_compl {α : Type} (s t : MySet α) :
    diff s t = inter s (compl t) := by
  sorry

/-- EXERCISE 3.7: Image distributes over union (`image f (s ∪ t) = image f s ∪ image f t`). -/
theorem image_union {α β : Type} (f : α → β) (s t : MySet α) :
    image f (union s t) = union (image f s) (image f t) := by
  sorry

/-- EXERCISE 3.8: Preimage preserves intersection (`preimage f (s ∩ t) = preimage f s ∩ preimage f t`). -/
theorem preimage_inter {α β : Type} (f : α → β) (s t : MySet β) :
    preimage f (inter s t) = inter (preimage f s) (preimage f t) := by
  sorry

/-- EXERCISE 3.9: Galois connection between `image` and `preimage`:
`subset (image f s) t ↔ subset s (preimage f t)`. -/
theorem image_subset_iff {α β : Type} (f : α → β) (s : MySet α) (t : MySet β) :
    subset (image f s) t ↔ subset s (preimage f t) := by
  sorry

end MySet

/-- Partial cluster agreement (`EqOn`): two node maps `f, g` agree on every node in subset `S`. -/
def EqOn {Pid S : Type} (f g : NodeMap Pid S) (A : MySet Pid) : Prop :=
  ∀ p, A p → f p = g p

/-- EXERCISE 3.10: `EqOn` is reflexive, symmetric, and transitive. -/
theorem eqOn_equiv {Pid S : Type} (A : MySet Pid) :
    (∀ f : NodeMap Pid S, EqOn f f A) ∧
    (∀ f g : NodeMap Pid S, EqOn f g A → EqOn g f A) ∧
    (∀ f g h : NodeMap Pid S, EqOn f g A → EqOn g h A → EqOn f h A) := by
  sorry

/-- EXERCISE 3.11: Antitonicity in the subset — agreeing on a larger cluster `B` implies agreeing
on any sub-cluster `A ⊆ B`. -/
theorem eqOn_mono {Pid S : Type} {f g : NodeMap Pid S} {A B : MySet Pid}
    (hSub : MySet.subset A B) (hEq : EqOn f g B) :
    EqOn f g A := by
  sorry

/-- EXERCISE 3.12: Agreeing on `A ∪ B` iff agreeing on `A` and agreeing on `B`. -/
theorem eqOn_union_iff {Pid S : Type} {f g : NodeMap Pid S} {A B : MySet Pid} :
    EqOn f g (MySet.union A B) ↔ EqOn f g A ∧ EqOn f g B := by
  sorry

/-- EXERCISE 3.13: Updating a node `p ∉ A` preserves `EqOn` on `A` (core of `Cslib.FLP` silence!). -/
theorem eqOn_updateNode_of_not_mem {Pid S : Type} [DecidableEq Pid]
    (m : NodeMap Pid S) (A : MySet Pid) (p : Pid) (v : S) (hNotMem : ¬ A p) :
    EqOn (updateNode m p v) m A := by
  sorry

/-- EXERCISE 3.13a (Spaced Check — Cluster Frame Lemma):
If no target in `ops` belongs to sub-cluster `A`, then `updateBatch m ops` agrees with `m` on `A`.
Challenge: prove this directly by `induction ops generalizing m` + `eqOn_equiv` (`3.10`) + `3.13`
(without calling `1.7`) to verify your accumulator reflex still fires cleanly. -/
theorem eqOn_updateBatch_of_disjoint {Pid S : Type} [DecidableEq Pid]
    (m : NodeMap Pid S) (ops : List (Pid × S)) (A : MySet Pid)
    (hDisj : ∀ p v, (p, v) ∈ ops → ¬ A p) :
    EqOn (updateBatch m ops) m A := by
  sorry

/-- EXERCISE 3.14: Updating the same node `p` to the same value `v` in two maps that agree on `A`
makes them agree on `A ∪ {p}`. -/
theorem eqOn_updateNode_both {Pid S : Type} [DecidableEq Pid]
    {m1 m2 : NodeMap Pid S} {A : MySet Pid} (hEq : EqOn m1 m2 A) (p : Pid) (v : S) :
    EqOn (updateNode m1 p v) (updateNode m2 p v) (MySet.union A (fun q => q = p)) := by
  sorry

/-- EXERCISE 3.15: Agreement on `MySet.univ` implies full functional equality `f = g`. -/
theorem eqOn_univ_iff {Pid S : Type} (f g : NodeMap Pid S) :
    EqOn f g MySet.univ ↔ f = g := by
  sorry

-- ============================================================================
-- PART 4: FINITE VOTE COUNTING & THE THREE QUORUM INTERSECTION LAWS
-- ============================================================================

/-- EXERCISE 4.1: `List.countP p l ≤ l.length` for any boolean predicate `p`. -/
theorem countP_le_length {α : Type} (p : α → Bool) (l : List α) :
    l.countP p ≤ l.length := by
  sorry

/-- EXERCISE 4.2: Strictly positive count iff some element in `l` satisfies `p`. -/
theorem countP_pos_iff_exists {α : Type} (p : α → Bool) (l : List α) :
    0 < l.countP p ↔ ∃ x ∈ l, p x = true := by
  sorry

/-- EXERCISE 4.3: Monotonicity of `countP`: pointwise implication `p x → q x` on `l` implies `countP p l ≤ countP q l`. -/
theorem countP_mono {α : Type} {p q : α → Bool} {l : List α}
    (hImp : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  sorry

/-- EXERCISE 4.4: Complement sum law: `countP p l + countP (!p ·) l = l.length`. -/
theorem countP_add_not {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  sorry

/-- EXERCISE 4.5: **Inclusion-Exclusion Law** for `List.countP`:
`countP (p || q) l + countP (p && q) l = countP p l + countP q l`. -/
theorem countP_or_add_and {α : Type} (p q : α → Bool) (l : List α) :
    l.countP (fun x => p x || q x) + l.countP (fun x => p x && q x) =
    l.countP p + l.countP q := by
  sorry

/-- EXERCISE 4.6: **Pigeonhole Intersection Lemma**:
If `countP p l + countP q l > l.length`, then `p` and `q` share a common member in `l`! -/
theorem pigeonhole_inter {α : Type} (p q : α → Bool) (l : List α)
    (hSum : l.length < l.countP p + l.countP q) :
    ∃ x ∈ l, p x = true ∧ q x = true := by
  sorry

/-- EXERCISE 4.7: **Quorum Law 1 — Majority Quorum Intersection**:
Any two strict majorities (`2 * |Q₁| > N` and `2 * |Q₂| > N`) share at least one node in `nodes`! -/
theorem majority_quorum_inter {α : Type} (q1 q2 : α → Bool) (nodes : List α)
    (h1 : nodes.length < 2 * nodes.countP q1)
    (h2 : nodes.length < 2 * nodes.countP q2) :
    ∃ p ∈ nodes, q1 p = true ∧ q2 p = true := by
  sorry

/-- EXERCISE 4.8: **Quorum Law 2 — Flexible Read/Write Quorum Intersection (`R + W > N`)**:
Any write quorum `qW` and read quorum `qR` with `|qW| + |qR| > N` share at least one node! -/
theorem rw_quorum_inter {α : Type} (qW qR : α → Bool) (nodes : List α)
    (hRW : nodes.length < nodes.countP qW + nodes.countP qR) :
    ∃ p ∈ nodes, qW p = true ∧ qR p = true := by
  sorry

/-- EXERCISE 4.9: Subtraction bound for faulty nodes:
`countP p l ≤ countP (p && !faulty) l + countP faulty l`. -/
theorem countP_le_honest_add_faulty {α : Type} (p faulty : α → Bool) (l : List α) :
    l.countP p ≤ l.countP (fun x => p x && !faulty x) + l.countP faulty := by
  sorry

/-- EXERCISE 4.10: **Quorum Law 3 — Byzantine Honest Quorum Intersection**:
If `|Q₁| + |Q₂| > N + f` and at most `f` nodes are faulty (`|Faulty| ≤ f`), then `Q₁ ∩ Q₂`
contains at least one **honest** node (`faulty p = false`)! -/
theorem byzantine_quorum_inter {α : Type} (q1 q2 faulty : α → Bool) (nodes : List α) (f : Nat)
    (hQuorum : nodes.length + f < nodes.countP q1 + nodes.countP q2)
    (hFaulty : nodes.countP faulty ≤ f) :
    ∃ p ∈ nodes, q1 p = true ∧ q2 p = true ∧ faulty p = false := by
  sorry

/-- EXERCISE 4.11: Classic BFT `3f + 1` corollary: in a cluster of size `N = 3f + 1`, any two
quorums of size `≥ 2f + 1` intersect in at least one honest node when `|Faulty| ≤ f`. -/
theorem bft_3f_plus_1_quorum_inter {α : Type} (q1 q2 faulty : α → Bool) (nodes : List α) (f : Nat)
    (hN : nodes.length = 3 * f + 1)
    (h1 : 2 * f + 1 ≤ nodes.countP q1)
    (h2 : 2 * f + 1 ≤ nodes.countP q2)
    (hFaulty : nodes.countP faulty ≤ f) :
    ∃ p ∈ nodes, q1 p = true ∧ q2 p = true ∧ faulty p = false := by
  sorry

/-- EXERCISE 4.12: **3-Way Majority Non-Intersection Counterexample**:
Two majorities always intersect, but THREE majorities on `[0, 1, 2]` need NOT have a common node! -/
theorem three_majorities_no_common_node :
    let nodes : List Nat := [0, 1, 2]
    let q1 (x : Nat) : Bool := x == 0 || x == 1
    let q2 (x : Nat) : Bool := x == 1 || x == 2
    let q3 (x : Nat) : Bool := x == 0 || x == 2
    2 * nodes.countP q1 > nodes.length ∧
    2 * nodes.countP q2 > nodes.length ∧
    2 * nodes.countP q3 > nodes.length ∧
    nodes.all (fun x => !(q1 x && q2 x && q3 x)) = true := by
  sorry

/-- EXERCISE 4.13: Quorum Read-After-Write visibility: if every node in write quorum `qW` stores
epoch `e`, and read quorum `qR` satisfies `|qW| + |qR| > N`, then `qR` contains a node with epoch `e`. -/
theorem quorum_read_sees_write {α : Type} (qW qR : α → Bool) (nodes : List α)
    (epochMap : NodeMap α Nat) (e : Nat)
    (hRW : nodes.length < nodes.countP qW + nodes.countP qR)
    (hWritten : ∀ p ∈ nodes, qW p = true → epochMap p = e) :
    ∃ p ∈ nodes, qR p = true ∧ epochMap p = e := by
  sorry

/-- EXERCISE 4.14: Unique leader per term via majority votes: if each node votes for at most one
candidate (`vote : Pid → Option Cand`), two distinct candidates cannot BOTH win a majority! -/
theorem majority_vote_unique_leader {Pid Cand : Type} [DecidableEq Cand]
    (nodes : List Pid) (vote : Pid → Option Cand) (c1 c2 : Cand)
    (h1 : nodes.length < 2 * nodes.countP (fun p => decide (vote p = some c1)))
    (h2 : nodes.length < 2 * nodes.countP (fun p => decide (vote p = some c2))) :
    c1 = c2 := by
  sorry

/-- EXERCISE 4.15: Monotonicity of quorum satisfaction: if `q` is a quorum (`k ≤ countP q nodes`)
and every `p ∈ q` is also in `q'`, then `q'` is also a quorum. -/
theorem quorum_upward_closed {α : Type} (q q' : α → Bool) (nodes : List α) (k : Nat)
    (hQ : k ≤ nodes.countP q) (hSub : ∀ p ∈ nodes, q p = true → q' p = true) :
    k ≤ nodes.countP q' := by
  sorry

/-- EXERCISE 4.16: Single-node failure tolerance: in a cluster of `2f + 1` nodes (`N = 2f + 1`),
if at most `f` nodes are down, the surviving (`!down`) nodes STILL form a strict majority (`2 * |alive| > N`)! -/
theorem majority_survives_f_crashes {α : Type} (down : α → Bool) (nodes : List α) (f : Nat)
    (hN : nodes.length = 2 * f + 1) (hDown : nodes.countP down ≤ f) :
    nodes.length < 2 * nodes.countP (fun p => !down p) := by
  sorry

-- ============================================================================
-- PART 5: ASYNCHRONOUS NETWORK MEDIUMS — `WireSet` vs `MsgBag` & COMMUTATIVITY
-- Source after drilling: `Cslib/Computability/Distributed/FLP/Algorithm.lean`
-- ============================================================================

/-- Duplicating, monotonic network wire (`Paxos`/`Raft` safety model): once sent, a message
can be delivered 0, 1, or arbitrarily many times. -/
abbrev WireSet (M : Type) := MySet M

def sendWire {M : Type} (w : WireSet M) (m : M) : WireSet M :=
  fun x => x = m ∨ w x

/-- EXERCISE 5.1: Sending a message to a `WireSet` makes it present and preserves all prior messages. -/
theorem sendWire_mem_and_mono {M : Type} (w : WireSet M) (m : M) :
    sendWire w m m ∧ MySet.subset w (sendWire w m) := by
  sorry

/-- EXERCISE 5.2: Duplicating a send on a `WireSet` is idempotent. -/
theorem sendWire_idem {M : Type} (w : WireSet M) (m : M) :
    sendWire (sendWire w m) m = sendWire w m := by
  sorry

/-- EXERCISE 5.3: Sending two messages on a `WireSet` commutes. -/
theorem sendWire_comm {M : Type} (w : WireSet M) (m1 m2 : M) :
    sendWire (sendWire w m1) m2 = sendWire (sendWire w m2) m1 := by
  sorry

/-- Exact occurrence-counted message bag (`Multiset`, `Cslib.FLP` network model). -/
abbrev MsgBag (M : Type) := M → Nat

def emptyBag {M : Type} : MsgBag M := fun _ => 0

def addMsg {M : Type} [DecidableEq M] (b : MsgBag M) (m : M) : MsgBag M :=
  fun x => if x = m then b x + 1 else b x

def removeMsg {M : Type} [DecidableEq M] (b : MsgBag M) (m : M) : MsgBag M :=
  fun x => if x = m then b x - 1 else b x

def memBag {M : Type} (m : M) (b : MsgBag M) : Prop := 0 < b m

/-- EXERCISE 5.4: `addMsg` increments the target message count by 1 and leaves others unchanged. -/
theorem addMsg_count {M : Type} [DecidableEq M] (b : MsgBag M) (m x : M) :
    (addMsg b m m = b m + 1) ∧ (x ≠ m → addMsg b m x = b x) := by
  sorry

/-- EXERCISE 5.5: `removeMsg` decrements the target message count by 1 and leaves others unchanged. -/
theorem removeMsg_count {M : Type} [DecidableEq M] (b : MsgBag M) (m x : M) :
    (removeMsg b m m = b m - 1) ∧ (x ≠ m → removeMsg b m x = b x) := by
  sorry

/-- EXERCISE 5.6: Adding a message guarantees `memBag m (addMsg b m)`. -/
theorem memBag_add_self {M : Type} [DecidableEq M] (b : MsgBag M) (m : M) :
    memBag m (addMsg b m) := by
  sorry

/-- EXERCISE 5.7: `addMsg` is commutative (`addMsg (addMsg b m1) m2 = addMsg (addMsg b m2) m1`). -/
theorem addMsg_comm {M : Type} [DecidableEq M] (b : MsgBag M) (m1 m2 : M) :
    addMsg (addMsg b m1) m2 = addMsg (addMsg b m2) m1 := by
  sorry

/-- EXERCISE 5.8: `removeMsg` is commutative (`removeMsg (removeMsg b m1) m2 = removeMsg (removeMsg b m2) m1`). -/
theorem removeMsg_comm {M : Type} [DecidableEq M] (b : MsgBag M) (m1 m2 : M) :
    removeMsg (removeMsg b m1) m2 = removeMsg (removeMsg b m2) m1 := by
  sorry

/-- EXERCISE 5.9: Removing immediately after adding cancels out (`removeMsg (addMsg b m) m = b`). -/
theorem removeMsg_addMsg_cancel {M : Type} [DecidableEq M] (b : MsgBag M) (m : M) :
    removeMsg (addMsg b m) m = b := by
  sorry

/-- EXERCISE 5.10: Adding after removing cancels out WHEN `memBag m b` (`0 < b m`).
(Notice why `memBag m b` is required — `Nat` subtraction underflow at `b m = 0`!) -/
theorem addMsg_removeMsg_cancel {M : Type} [DecidableEq M] (b : MsgBag M) (m : M)
    (hMem : memBag m b) :
    addMsg (removeMsg b m) m = b := by
  sorry

/-- EXERCISE 5.11: `addMsg` and `removeMsg` commute on distinct messages (`m1 ≠ m2`). -/
theorem addMsg_removeMsg_comm_of_ne {M : Type} [DecidableEq M] (b : MsgBag M)
    {m1 m2 : M} (hne : m1 ≠ m2) :
    addMsg (removeMsg b m1) m2 = removeMsg (addMsg b m2) m1 := by
  sorry

/-- Add a list of outgoing messages to a `MsgBag`. -/
def addMsgs {M : Type} [DecidableEq M] (b : MsgBag M) : List M → MsgBag M
  | []      => b
  | m :: ms => addMsgs (addMsg b m) ms

/-!
### COLD TRANSFER CHECK — Same Pattern, New Accumulator (`MsgBag`)
`addMsgs` has the exact same tail-recursive shape as `updateBatch` (`b` is the moving state).
Run the 4-point pre-flight checklist from Part 1 without looking back before tackling `5.12–5.15`.
-/

/-- EXERCISE 5.11a: Frame lemma for `addMsgs` — messages absent from `ms` keep their exact count. -/
theorem addMsgs_preserves_untouched {M : Type} [DecidableEq M]
    (b : MsgBag M) (ms : List M) (q : M) (hNotIn : ∀ m ∈ ms, q ≠ m) :
    addMsgs b ms q = b q := by
  sorry

/-- EXERCISE 5.11b: Monotonicity of `addMsgs` — sending a batch never decreases any message's count. -/
theorem addMsgs_mono {M : Type} [DecidableEq M]
    (b : MsgBag M) (ms : List M) (q : M) :
    b q ≤ addMsgs b ms q := by
  sorry

/-- EXERCISE 5.11c (Bridge to Part 4): Exact closed-form count after `addMsgs`. -/
theorem addMsgs_count_eq {M : Type} [DecidableEq M]
    (b : MsgBag M) (ms : List M) (q : M) :
    addMsgs b ms q = b q + ms.countP (fun x => decide (x = q)) := by
  sorry

/-- EXERCISE 5.12: `addMsgs` commutes with a single `addMsg`.
Hint: `induction ms generalizing b`. -/
theorem addMsgs_addMsg_comm {M : Type} [DecidableEq M] (b : MsgBag M) (m : M) (ms : List M) :
    addMsgs (addMsg b m) ms = addMsg (addMsgs b ms) m := by
  sorry

/-- EXERCISE 5.13: `addMsgs` is associative over list append (`addMsgs b (ms1 ++ ms2) = addMsgs (addMsgs b ms1) ms2`). -/
theorem addMsgs_append {M : Type} [DecidableEq M] (b : MsgBag M) (ms1 ms2 : List M) :
    addMsgs b (ms1 ++ ms2) = addMsgs (addMsgs b ms1) ms2 := by
  sorry

/-- EXERCISE 5.14: `addMsgs` commutes with `removeMsg` when the removed message is already present
(`memBag m b`). Hint: `induction ms generalizing b` and split on `m' = m`. -/
theorem addMsgs_removeMsg_comm {M : Type} [DecidableEq M] (b : MsgBag M) (m : M) (ms : List M)
    (hMem : memBag m b) :
    addMsgs (removeMsg b m) ms = removeMsg (addMsgs b ms) m := by
  sorry

/-- Distributed asynchronous network configuration (`Cslib.FLP` style):
local state per process + in-flight `MsgBag (P × M)` of addressed messages. -/
@[ext]
structure NetConfig (P S M : Type) where
  localState : NodeMap P S
  wire       : MsgBag (P × M)

/-- Single asynchronous delivery step: process `p` receives `m`, updates its own local state via
`handler p (s p) m`, and emits outgoing messages into `wire`. -/
def deliverStep {P S M : Type} [DecidableEq P] [DecidableEq M]
    (handler : P → S → M → S × List (P × M))
    (cfg : NetConfig P S M) (p : P) (m : M) : NetConfig P S M :=
  let (s', outMsgs) := handler p (cfg.localState p) m
  { localState := updateNode cfg.localState p s'
    wire       := addMsgs (removeMsg cfg.wire (p, m)) outMsgs }

/-- EXERCISE 5.15 (**Boss — Process-Disjoint Message Commutativity**, engine of `Cslib.FLP.CanReachVia.diamond`):
If `p1 ≠ p2` and both `(p1, m1)` and `(p2, m2)` are in `cfg.wire`, delivering `(p1, m1)` then `(p2, m2)`
produces the EXACT SAME `NetConfig` as delivering `(p2, m2)` then `(p1, m1)`! -/
theorem deliverStep_comm {P S M : Type} [DecidableEq P] [DecidableEq M]
    (handler : P → S → M → S × List (P × M))
    (cfg : NetConfig P S M) {p1 p2 : P} (hne : p1 ≠ p2) (m1 m2 : M)
    (h1 : memBag (p1, m1) cfg.wire) (h2 : memBag (p2, m2) cfg.wire) :
    deliverStep handler (deliverStep handler cfg p1 m1) p2 m2 =
    deliverStep handler (deliverStep handler cfg p2 m2) p1 m1 := by
  sorry

-- ============================================================================
-- PART 6: EPISTEMIC BOUNDARIES & OBSERVATIONAL INDISTINGUISHABILITY
-- Source after drilling: `MetastableByDesign/Defense/ProtectedServer.lean` Part 1
-- ============================================================================

/-- Server-side epistemic world (`MetastableByDesign` Part 1):
the server observes `arrivalTime` and `now`, but CANNOT observe the client's private `clientTimeout`! -/
structure TimeoutWorld where
  arrivalTime   : Nat
  now           : Nat
  clientTimeout : Nat
  deriving DecidableEq, Repr

/-- What the server actually observes (arrival time & current clock — NO `clientTimeout`!). -/
def observeAtServer (w : TimeoutWorld) : Nat × Nat := (w.arrivalTime, w.now)

/-- Ground truth: has the client already abandoned this socket? -/
def isGhost (w : TimeoutWorld) : Prop := w.clientTimeout < w.now - w.arrivalTime

/-- EXERCISE 6.1: **Epistemic Timeout Indistinguishability**:
For any positive sojourn `sojourn > 0`, construct two worlds (`wLive`, `wGhost`) with the
EXACT SAME `observeAtServer` where `wGhost` is already abandoned (`isGhost`) and `wLive` is still live (`¬ isGhost`)! -/
theorem epistemic_timeout_indistinguishable (arrival sojourn : Nat) (hPos : 0 < sojourn) :
    ∃ wLive wGhost : TimeoutWorld,
      observeAtServer wLive = observeAtServer wGhost ∧
      ¬ isGhost wLive ∧ isGhost wGhost := by
  sorry

/-- EXERCISE 6.2: **Impossibility of Static Server-Side Ghost Detection**:
No deterministic server drop policy `shouldDrop : Nat × Nat → Bool` observing only `observeAtServer`
can simultaneously drop all ghosts (`isGhost w → shouldDrop = true`) and keep all live requests
(`¬ isGhost w → shouldDrop = false`)! -/
theorem static_server_drop_guess_fails (shouldDrop : Nat × Nat → Bool) :
    ¬ (∀ w : TimeoutWorld, (isGhost w → shouldDrop (observeAtServer w) = true) ∧
                           (¬ isGhost w → shouldDrop (observeAtServer w) = false)) := by
  sorry

/-- EXERCISE 6.3: Even if the server knows an upper bound `B` on sojourn (`now - arrival ≤ B`),
any static drop threshold `T > 0` STILL misclassifies either a fast-timeout client (`clientTimeout < T`)
or a patient client (`clientTimeout ≥ T`)! -/
theorem static_threshold_misclassifies (T : Nat) (_hT : 0 < T) :
    (∃ wGhost : TimeoutWorld, wGhost.now - wGhost.arrivalTime < T ∧ isGhost wGhost) ∨
    (∃ wLive : TimeoutWorld, T ≤ wLive.now - wLive.arrivalTime ∧ ¬ isGhost wLive) := by
  sorry

/-- Asynchronous failure-detector world: a monitor receives `heartbeatCount` up to `now`,
unable to distinguish a crashed peer from a peer whose packets are delayed past `now`. -/
inductive PeerStatus where
  | aliveDelayed
  | crashed
  deriving DecidableEq, Repr

structure AsyncMonitorWorld where
  status        : PeerStatus
  lastHeartbeat : Nat
  now           : Nat
  deriving DecidableEq, Repr

def obsAtMonitor (w : AsyncMonitorWorld) : Nat × Nat := (w.lastHeartbeat, w.now)

/-- EXERCISE 6.4: **Crash vs. Slow-Network Indistinguishability**:
For any `lastHb` and `now`, a crashed peer and a delayed alive peer produce identical monitor observations! -/
theorem crash_vs_slow_indistinguishable (lastHb now : Nat) :
    ∃ wAlive wCrash : AsyncMonitorWorld,
      obsAtMonitor wAlive = obsAtMonitor wCrash ∧
      wAlive.status = .aliveDelayed ∧ wCrash.status = .crashed := by
  sorry

/-- EXERCISE 6.5: **Impossibility of a Perfect Asynchronous Failure Detector**:
No monitor function `suspectCrashed : Nat × Nat → Bool` can return `true` iff `w.status = .crashed`. -/
theorem no_perfect_async_failure_detector (suspectCrashed : Nat × Nat → Bool) :
    ¬ (∀ w : AsyncMonitorWorld, suspectCrashed (obsAtMonitor w) = true ↔ w.status = .crashed) := by
  sorry

/-- Asymmetric partition world for a 2-node primary/backup cluster. -/
inductive Role where
  | primary
  | backup
  deriving DecidableEq, Repr

structure ClusterWorld where
  primaryAlive : Bool
  linkUp       : Bool
  deriving DecidableEq, Repr

/-- What the backup observes: it hears a heartbeat iff the primary is alive AND the link is up. -/
def backupHearsHeartbeat (w : ClusterWorld) : Bool := w.primaryAlive && w.linkUp

/-- EXERCISE 6.6: To the backup, a network partition (`primaryAlive = true, linkUp = false`) is
epistemically indistinguishable from a primary crash (`primaryAlive = false, linkUp = true`)! -/
theorem partition_indistinguishable_to_backup :
    let wPart  : ClusterWorld := ⟨true, false⟩
    let wCrash : ClusterWorld := ⟨false, true⟩
    backupHearsHeartbeat wPart = backupHearsHeartbeat wCrash ∧
    wPart.primaryAlive = true ∧ wCrash.primaryAlive = false := by
  sorry

/-- A backup that promotes unilaterally whenever `backupHearsHeartbeat w = false`. -/
def backupRoleAfterTimeout (w : ClusterWorld) : Role :=
  if backupHearsHeartbeat w then .backup else .primary

/-- EXERCISE 6.7: **Asymmetric Partition Split-Brain**:
Unilateral heartbeat promotion creates TWO simultaneous primaries under a network partition! -/
theorem unilateral_promotion_split_brain :
    ∃ w : ClusterWorld, w.primaryAlive = true ∧ backupRoleAfterTimeout w = .primary := by
  sorry

/-- EXERCISE 6.8: **Universal Impossibility of Safe Unilateral Failover**:
ANY backup promotion policy `promote : Bool → Role` that promotes on primary crash (`wCrash`)
MUST ALSO cause split-brain under a network partition (`wPart`)! -/
theorem any_crash_failover_without_quorum_splits_brain (promote : Bool → Role)
    (hFailoverOnCrash : promote (backupHearsHeartbeat ⟨false, true⟩) = .primary) :
    ∃ w : ClusterWorld, w.primaryAlive = true ∧ promote (backupHearsHeartbeat w) = .primary := by
  sorry

/-- EXERCISE 6.9: **How Majority Quorums Eliminate Split-Brain**:
In a cluster `nodes`, if promotion requires a majority of nodes to grant an exclusive vote (`vote : Pid → Option Nat`),
then two distinct candidates `c1, c2` CANNOT both become primary in the same term! -/
theorem quorum_election_no_split_brain {Pid : Type}
    (nodes : List Pid) (vote : Pid → Option Nat) (c1 c2 : Nat)
    (h1 : nodes.length < 2 * nodes.countP (fun p => decide (vote p = some c1)))
    (h2 : nodes.length < 2 * nodes.countP (fun p => decide (vote p = some c2))) :
    c1 = c2 := by
  sorry

/-- Client-observed read world: a client reads value `v` from a replica, unable to tell whether
`v` is fresh or stale from a partitioned replica without a quorum/fence token. -/
structure ReadWorld where
  replicaVal : Nat
  latestVal  : Nat
  deriving DecidableEq, Repr

def clientReadObs (w : ReadWorld) : Nat := w.replicaVal

/-- EXERCISE 6.10: Without a version/quorum proof, a client observing `v` cannot distinguish
a fresh read (`replicaVal = latestVal`) from a stale read (`replicaVal ≠ latestVal`). -/
theorem read_fresh_vs_stale_indistinguishable (v : Nat) :
    ∃ wFresh wStale : ReadWorld,
      clientReadObs wFresh = clientReadObs wStale ∧
      wFresh.replicaVal = wFresh.latestVal ∧
      wStale.replicaVal ≠ wStale.latestVal := by
  sorry

/-- EXERCISE 6.11: No client-side validator `isFresh : Nat → Bool` depending only on the raw value
can reject all stale reads while accepting all fresh reads. -/
theorem no_value_only_staleness_detector (isFresh : Nat → Bool) :
    ¬ (∀ w : ReadWorld, isFresh (clientReadObs w) = true ↔ w.replicaVal = w.latestVal) := by
  sorry

/-- EXERCISE 6.12: Prove the general Epistemic Indistinguishability Meta-Theorem:
for ANY world type `W`, observation map `obs : W → O`, and property `P : W → Prop`,
if two worlds have the same observation but disagree on `P`, no observer-only decision function can decide `P`! -/
theorem epistemic_impossibility_general {W O : Type} (obs : W → O) (P : W → Prop)
    (w1 w2 : W) (hObs : obs w1 = obs w2) (h1 : P w1) (h2 : ¬ P w2) :
    ∀ decideP : O → Bool, ¬ (∀ w, decideP (obs w) = true ↔ P w) := by
  sorry

/-- EXERCISE 6.13: Refining an observation map (`obs' : W → O'` such that `f ∘ obs' = obs`)
preserves distinguishability, while coarsening (`obs = f ∘ obs'`) can only LOSE information:
if `obs' w1 = obs' w2`, then `obs w1 = obs w2`. -/
theorem epistemic_coarsening_preserves_indistinguishability {W O O' : Type}
    (obs' : W → O') (f : O' → O) (w1 w2 : W) (h : obs' w1 = obs' w2) :
    f (obs' w1) = f (obs' w2) := by
  sorry

/-- EXERCISE 6.14: Adding a fencing epoch to the observation (`obsWithEpoch w := (w.replicaVal, w.epoch)`)
BREAKS indistinguishability whenever two worlds have different epochs! -/
theorem fencing_epoch_breaks_indistinguishability (v e1 e2 : Nat) (hne : e1 ≠ e2) :
    (v, e1) ≠ (v, e2) := by
  sorry

-- ============================================================================
-- PART 7: AUDITING HIDDEN ENGINEERING ASSUMPTIONS (CONSULTING POST-MORTEM CLINIC)
-- Source after drilling: `MetastableByDesign/Audits/ConventionalPlaybook.lean`
-- ============================================================================

-- 7A: Per-IP Rate Limiter Audits

/-- EXERCISE 7.1 (**Per-IP Unbounded Aggregate Overload**):
For ANY server capacity `cap` and ANY positive per-IP limit `perIpLimit ≥ 1`, there exists a
fleet of `numIps` distinct IPs each sending `1 ≤ perIpLimit` request whose aggregate traffic
strictly exceeds `cap`! -/
theorem per_ip_unbounded_aggregate_overload (cap perIpLimit : Nat) (hLim : 1 ≤ perIpLimit) :
    ∃ numIps : Nat, 1 ≤ perIpLimit ∧ cap < numIps * 1 := by
  sorry

/-- EXERCISE 7.2 (**Per-IP Shared-NAT Collateral Starvation**):
When two tenants (noisy + innocent) share one NAT IP with quota `perIpLimit`, if the noisy tenant
consumes `perIpLimit` tokens first, the innocent tenant gets `0` remaining quota (`perIpLimit - perIpLimit = 0`),
even when the server has huge global spare capacity `serverCap`! -/
theorem per_ip_shared_nat_collateral_damage (perIpLimit serverCap : Nat)
    (hCap : perIpLimit < serverCap) :
    let remainingForInnocent := perIpLimit - perIpLimit
    remainingForInnocent = 0 ∧ perIpLimit < serverCap := by
  sorry

-- 7B: Universal Static Timeout Cliff Audits

/-- Overloaded queue condition: `fleetSize` concurrent clients saturate a server of rate `mu`
past static timeout `tau` whenever `tau * mu < fleetSize`. -/
def exceedsTimeout (fleetSize tau mu : Nat) : Prop := tau * mu < fleetSize

/-- EXERCISE 7.3 (**No Universal Static Timeout**):
For ANY static client timeout `tau` and ANY server throughput `mu`, there exists a fleet size `N`
that triggers timeout overload (`exceedsTimeout N tau mu`)! -/
theorem no_universal_static_timeout (tau mu : Nat) :
    ∃ N : Nat, exceedsTimeout N tau mu := by
  sorry

/-- EXERCISE 7.4 (**Raised Timeout Survives Today, Collapses on Growth**):
Raising timeout from `tau1` to `tau2 > tau1` rescues current fleet `N_today` (`tau1 * mu < N_today ≤ tau2 * mu`),
yet there ALWAYS exists a grown fleet `N_future > N_today` that still collapses under `tau2`! -/
theorem raised_timeout_survives_today_collapses_on_growth
    (tau1 tau2 mu N_today : Nat)
    (_hOldFail : exceedsTimeout N_today tau1 mu)
    (hNewOk : ¬ exceedsTimeout N_today tau2 mu) :
    ∃ N_future : Nat, N_today < N_future ∧ exceedsTimeout N_future tau2 mu := by
  sorry

-- 7C: Fast-Fail `TCP RST` Retry Amplification & Exponential Backoff

/-- EXERCISE 7.5 (**TCP RST Doubles Storm Load**):
When `k > 0` rejected clients immediately retry on receiving a fast `TCP RST`, total SYN arrivals
equal `k + k = 2 * k`, strictly greater than `k` (and `2×` the load of silent-drop / backoff)! -/
theorem tcp_rst_amplifies_and_doubles_storm (k : Nat) (hk : 0 < k) :
    k + k = 2 * k ∧ k < k + k := by
  sorry

/-- EXERCISE 7.6 (**Exponential Backoff Strictly Doubles**):
For any positive base interval `base > 0`, `base * 2^n < base * 2^(n+1)` for every retry attempt `n`. -/
theorem backoff_strictly_doubles (base n : Nat) (hBase : 0 < base) :
    base * 2 ^ n < base * 2 ^ (n + 1) := by
  sorry

/-- EXERCISE 7.7 (**Rogue Client Starves Polite SDK Across Trust Boundary**):
In a shared queue of capacity `cap`, if a polite SDK backs off to `1` req/tick while a rogue client
sends `cap` reqs/tick, total arrivals `cap + 1` strictly exceed `cap` regardless of how polite the SDK is! -/
theorem rogue_client_defeats_polite_backoff (cap politeRate : Nat) (hPolite : 1 ≤ politeRate) :
    cap < cap + politeRate := by
  sorry

-- 7D: Sloppy Quorum (`R + W ≤ N`) Stale Read Audits

/-- EXERCISE 7.8 (**Concrete Sloppy Quorum Stale Read on `N = 4, W = 2, R = 2`**):
When `W + R = N` (`2 + 2 = 4`), write quorum `{0, 1}` and read quorum `{2, 3}` are completely disjoint! -/
theorem sloppy_quorum_n4_disjoint :
    let nodes : List Nat := [0, 1, 2, 3]
    let qW (x : Nat) : Bool := x < 2
    let qR (x : Nat) : Bool := 2 ≤ x
    nodes.countP qW = 2 ∧
    nodes.countP qR = 2 ∧
    nodes.all (fun x => !(qW x && qR x)) = true := by
  sorry

/-- Helper: `countP (· < k)` on `List.range n` equals `min k n`. -/
theorem countP_lt_range (k n : Nat) :
    (List.range n).countP (fun x => decide (x < k)) = min k n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_cons, List.countP_nil]
    by_cases h : m < k
    · simp [h]; omega
    · simp [h]; omega

/-- Helper: `countP (fun x => k ≤ x && x < k + r)` on `List.range n` when `k + r ≤ n`. -/
theorem countP_interval_range (k r n : Nat) (hLe : k + r ≤ n) :
    (List.range n).countP (fun x => decide (k ≤ x && x < k + r)) = r := by
  have hGen : ∀ m, (List.range m).countP (fun x => decide (k ≤ x && x < k + r)) =
      if m ≤ k then 0 else min m (k + r) - k := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.countP_append, ih, List.countP_cons, List.countP_nil]
      by_cases hj : k ≤ j ∧ j < k + r
      · have hcond : decide (k ≤ j && j < k + r) = true := by simp [hj.1, hj.2]
        rw [hcond]; simp; split <;> split <;> omega
      · have hcond : decide (k ≤ j && j < k + r) = false := by
          by_cases h1 : k ≤ j
          · have h2 : ¬ j < k + r := fun hlt => hj ⟨h1, hlt⟩
            simp [h1, h2]
          · simp [h1]
        rw [hcond]; simp; split <;> split <;> omega
  rw [hGen n]
  split <;> omega

/-- EXERCISE 7.9 (**General Sloppy Quorum Disjointness Theorem**):
For ANY cluster size `N` and ANY `W, R` with `W + R ≤ N`, there exist a write quorum `qW` of size `W`
and a read quorum `qR` of size `R` over `List.range N` that are **completely disjoint**! -/
theorem sloppy_quorum_general_disjoint (N W R : Nat) (hSloppy : W + R ≤ N) :
    let nodes := List.range N
    let qW (x : Nat) : Bool := decide (x < W)
    let qR (x : Nat) : Bool := decide (W ≤ x && x < W + R)
    nodes.countP qW = W ∧
    nodes.countP qR = R ∧
    ∀ x ∈ nodes, ¬ (qW x = true ∧ qR x = true) := by
  sorry

/-- EXERCISE 7.10 (**Sloppy Quorum Stale Read Witness**):
For ANY `W + R ≤ N` with `1 ≤ R`, writing `newVal` to `qW` (`< W`) while leaving all other replicas
at `oldVal` (`oldVal ≠ newVal`) produces a valid read quorum `qR` where **EVERY** node in `qR`
returns `oldVal` (100% invisible write)! -/
theorem sloppy_quorum_total_stale_read (N W R oldVal newVal : Nat)
    (hSloppy : W + R ≤ N) (hR : 1 ≤ R) (hNe : oldVal ≠ newVal) :
    let nodes := List.range N
    let qR (x : Nat) : Bool := decide (W ≤ x && x < W + R)
    let stateAfterWrite : NodeMap Nat Nat := fun x => if x < W then newVal else oldVal
    nodes.countP qR = R ∧
    (∃ p ∈ nodes, qR p = true) ∧
    (∀ p ∈ nodes, qR p = true → stateAfterWrite p = oldVal ∧ stateAfterWrite p ≠ newVal) := by
  sorry

/-- EXERCISE 7.11 (**Open-Loop Fixed Concurrency Limit Failure**):
If a server fixes a static concurrency limit `L` without measuring latency, when downstream latency
grows from `d` to `k * d` (`k ≥ 2, L ≥ 1`), throughput `L / (k * d)` drops while queue wait exceeds
any SLA `< k * d`! Show algebraically that `L * d < L * (k * d)` whenever `1 ≤ L`, `1 ≤ d`, `2 ≤ k`. -/
theorem open_loop_latency_amplification (L d k : Nat) (hL : 1 ≤ L) (hd : 1 ≤ d) (hk : 2 ≤ k) :
    L * d < L * (k * d) := by
  sorry

/-- EXERCISE 7.12 (**Retry Amplification Factor Bound**):
If each client retries `r` times (`r ≥ 1`), `N` concurrent failing clients generate `N * (1 + r)`
total attempts — strictly exceeding `N` whenever `N ≥ 1`. -/
theorem retry_amplification_bound (N r : Nat) (hN : 1 ≤ N) (hr : 1 ≤ r) :
    N < N * (1 + r) := by
  sorry

/-- EXERCISE 7.13 (**Asymmetric Health-Check Blindness**):
A load balancer whose health check only tests `pingOk` (ignoring `storageOk`) routes traffic to a
blackhole node (`pingOk = true, storageOk = false`). Prove that `pingOk` and `pingOk && storageOk`
disagree on `⟨true, false⟩`. -/
theorem shallow_healthcheck_routes_to_blackhole :
    let pingOk := true
    let storageOk := false
    pingOk = true ∧ (pingOk && storageOk) = false := by
  sorry

/-- EXERCISE 7.14 (**Quorum Threshold Tightness**):
Combining Part 4 and Part 7: over `List.range N`, EVERY pair `(qW, qR)` of sizes `(W, R)` intersects
IF AND ONLY IF `W + R > N` (prove the `→` direction via contrapositive of `sloppy_quorum_general_disjoint`
and the `←` direction via `rw_quorum_inter`)! -/
theorem rw_quorum_tight_iff (N W R : Nat) (_hW : W ≤ N) (_hR : R ≤ N) :
    (∀ qW qR : Nat → Bool,
      (List.range N).countP qW = W → (List.range N).countP qR = R →
      ∃ p ∈ List.range N, qW p = true ∧ qR p = true) ↔
    N < W + R := by
  sorry

-- ============================================================================
-- PART 8: SPECIFICATION CLINIC — NON-VACUITY, DEADLOCK & REPLICATED CONFIG STORE CAPSTONE
-- ============================================================================

/-- Generic state-machine specification (`Init`, `Step`) + inductive reachability `SpecReach`. -/
structure Spec (S A : Type) where
  Init : S → Prop
  Step : S → A → S → Prop

inductive SpecReach {S A : Type} (spec : Spec S A) : S → Prop where
  | init {s} : spec.Init s → SpecReach spec s
  | step {s a s'} : SpecReach spec s → spec.Step s a s' → SpecReach spec s'

/-- EXERCISE 8.1 (**Pathology 1 — Vacuous `Init`**):
If `spec.Init` is unsatisfiable (`∀ s, ¬ spec.Init s`), then `SpecReach spec s` is empty — meaning
ANY safety property `P` (even `False`!) is "proved" vacuously! -/
theorem vacuous_init_proves_anything {S A : Type} (spec : Spec S A)
    (hEmpty : ∀ s, ¬ spec.Init s) (P : S → Prop) :
    ∀ s, SpecReach spec s → P s := by
  sorry

/-- EXERCISE 8.2 (**Pathology 2 — Deadlocked `Step`**):
If `spec.Step` is always `False`, then ANY property `P` that holds on `Init` is trivially
preserved by all transitions (even if the system can never make progress)! -/
theorem deadlocked_step_proves_any_init_prop {S A : Type} (spec : Spec S A)
    (hDead : ∀ s a s', ¬ spec.Step s a s') (P : S → Prop)
    (hInit : ∀ s, spec.Init s → P s) :
    ∀ s, SpecReach spec s → P s := by
  sorry

/-- EXERCISE 8.3 (**Non-Vacuity Gate — Ruling Out Vacuous `Init`**):
Exhibiting a single concrete 1-step witness trace (`Init s0 ∧ Step s0 a s1`) guarantees the spec
is neither vacuous (`∃ s, SpecReach spec s`) nor immediately deadlocked! -/
theorem non_vacuity_witness_rules_out_vacuous {S A : Type} (spec : Spec S A)
    (s0 s1 : S) (a : A) (hI : spec.Init s0) (hSt : spec.Step s0 a s1) :
    (∃ s, SpecReach spec s) ∧ ¬ (∀ s, SpecReach spec s → False) := by
  sorry

/-- A leaky epoch-store spec that FORGETS to check `e ≥ s.epoch` on writes. -/
def leakySpec : Spec Nat Nat where
  Init := fun s => s = 0
  Step := fun _ e s' => s' = e

/-- EXERCISE 8.4 (**Pathology 3 — Leaky Spec Breaks Monotonicity**):
Exhibit a concrete 2-step trace in `leakySpec` reaching `s = 5` and then rolling back to `s = 2 < 5`! -/
theorem leakySpec_allows_epoch_rollback :
    ∃ s0 s1 s2 : Nat,
      leakySpec.Init s0 ∧
      leakySpec.Step s0 5 s1 ∧
      leakySpec.Step s1 2 s2 ∧
      s2 < s1 := by
  sorry

-- 8B: CAPSTONE — 3-Node Replicated Config Store (`ConfigStore`)
-- Combines: NodeMaps (Part 1), Quorums (Part 4), Fencing (Part 6), and Non-Vacuity (Part 8)!

/-- Nodes in a 3-replica config cluster (`0, 1, 2`). -/
def cluster3 : List (Fin 3) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]

/-- State of a single replica: highest accepted epoch and stored value. -/
structure Replica where
  epoch : Nat
  val   : Nat
  deriving DecidableEq, Repr

/-- Global state of the 3-node Replicated Config Store. -/
structure StoreState where
  replicas  : NodeMap (Fin 3) Replica
  committed : Option (Nat × Nat)  -- `some (epoch, val)` once committed by a majority quorum

def StoreState.init : StoreState where
  replicas  := fun _ => ⟨0, 0⟩
  committed := none

/-- Quorum predicate: does a strict majority (`≥ 2` of 3) satisfy `p`? -/
def IsMaj3 (p : Fin 3 → Bool) : Prop :=
  cluster3.length < 2 * cluster3.countP p

inductive StoreAct where
  | write (q : Fin 3 → Bool) (e v : Nat)   -- write `(e, v)` to quorum `q` (only if every `r ∈ q` has `epoch < e`)
  | commit (e v : Nat)                     -- commit `(e, v)` if a majority already holds `(e, v)`

/-- Relational transition semantics for the 3-node Replicated Config Store. -/
inductive StoreStep : StoreState → StoreAct → StoreState → Prop where
  | write {s : StoreState} {q : Fin 3 → Bool} {e v : Nat}
      (hMaj : IsMaj3 q)
      (hFresh : ∀ p, q p = true → (s.replicas p).epoch < e) :
      StoreStep s (.write q e v)
        { s with replicas := fun p => if q p then ⟨e, v⟩ else s.replicas p }
  | commit {s : StoreState} {e v : Nat}
      (hMaj : IsMaj3 (fun p => decide (s.replicas p = ⟨e, v⟩)))
      (hMono : ∀ ce cv, s.committed = some (ce, cv) → ce ≤ e) :
      StoreStep s (.commit e v)
        { s with committed := some (e, v) }

def storeSpec : Spec StoreState StoreAct :=
  { Init := fun s => s = StoreState.init
    Step := StoreStep }

/-- Coupled invariant for `storeSpec`:
1. If `(ce, cv)` is committed, a majority of replicas have `epoch ≥ ce`, AND
2. Any replica at `epoch = ce` holds `val = cv`, AND
3. No two replicas at the SAME positive epoch `e > 0` disagree on `val`! -/
def StoreInv (s : StoreState) : Prop :=
  (∀ p1 p2 : Fin 3, 0 < (s.replicas p1).epoch →
    (s.replicas p1).epoch = (s.replicas p2).epoch →
    (s.replicas p1).val = (s.replicas p2).val) ∧
  (∀ ce cv, s.committed = some (ce, cv) →
    0 < ce ∧
    IsMaj3 (fun p => decide (ce ≤ (s.replicas p).epoch)) ∧
    (∀ p, (s.replicas p).epoch = ce → (s.replicas p).val = cv))

/-- EXERCISE 8.5: `StoreInv` holds in the initial state `StoreState.init`. -/
theorem storeInv_init : StoreInv StoreState.init := by
  sorry

/-- EXERCISE 8.6: Helper — every `p : Fin 3` is a member of `cluster3`. -/
theorem mem_cluster3 (p : Fin 3) : p ∈ cluster3 := by
  sorry

/-- EXERCISE 8.7: `StoreStep.write` preserves the replica epoch-value agreement invariant:
because `q` is a majority with `∀ p ∈ q, epoch p < e`, NO replica in `q` had epoch `e` before,
and can any replica OUTSIDE `q` already have epoch `e`? Wait — what if an earlier write at the
same epoch `e` wrote to another majority `q'`? By majority quorum intersection, `q ∩ q' ≠ ∅`,
so some `r ∈ q ∩ q'` already had `epoch r ≥ e`, contradicting `hFresh`!
Prove this key quorum-exclusion lemma: if `IsMaj3 q`, `∀ p, q p = true → epoch p < e`, and
`IsMaj3 (fun p => decide (e ≤ epoch p))`, derive `False`! -/
theorem write_quorum_cannot_overlap_ge_epoch (s : StoreState) (q : Fin 3 → Bool) (e : Nat)
    (hMajQ : IsMaj3 q)
    (hFresh : ∀ p, q p = true → (s.replicas p).epoch < e)
    (hMajGe : IsMaj3 (fun p => decide (e ≤ (s.replicas p).epoch))) :
    False := by
  sorry

/-- EXERCISE 8.8: Prove that a `StoreStep.write` strictly advances any replica it touches
(`(s.replicas p).epoch ≤ (s'.replicas p).epoch` for ALL `p : Fin 3`). -/
theorem write_monotone_epochs (s : StoreState) (q : Fin 3 → Bool) (e v : Nat)
    (hFresh : ∀ p, q p = true → (s.replicas p).epoch < e) (p : Fin 3) :
    (s.replicas p).epoch ≤ (if q p then (⟨e, v⟩ : Replica) else s.replicas p).epoch := by
  sorry

/-- EXERCISE 8.9: Prove that if `StoreStep.write q e v` fires when `s.committed = some (ce, cv)`
and `IsMaj3 (fun p => decide (ce ≤ (s.replicas p).epoch))`, then `ce < e` strictly!
Hint: Apply `majority_quorum_inter` to `q` and `(ce ≤ epoch ·)`. -/
theorem write_strictly_above_committed_epoch (s : StoreState) (q : Fin 3 → Bool) (e ce : Nat)
    (hMajQ : IsMaj3 q)
    (hFresh : ∀ p, q p = true → (s.replicas p).epoch < e)
    (hMajCe : IsMaj3 (fun p => decide (ce ≤ (s.replicas p).epoch))) :
    ce < e := by
  sorry

/-- EXERCISE 8.10: `StoreStep.commit` preserves `StoreInv` (provided `0 < e` whenever committing).
Let's prove directly that any `StoreStep.commit` with `0 < e` preserves `StoreInv`! -/
theorem storeInv_step_commit (s : StoreState) (e v : Nat) (hePos : 0 < e)
    (hInv : StoreInv s)
    (hMaj : IsMaj3 (fun p => decide (s.replicas p = ⟨e, v⟩))) :
    StoreInv { s with committed := some (e, v) } := by
  sorry

/-- EXERCISE 8.11 (**Safety — No Two Conflicting Commits at the Same Epoch**):
Under `StoreInv s`, if a majority holds `⟨e, v1⟩` and a majority holds `⟨e, v2⟩`, then `v1 = v2`! -/
theorem store_no_conflicting_commit (s : StoreState) (e v1 v2 : Nat)
    (h1 : IsMaj3 (fun p => decide (s.replicas p = ⟨e, v1⟩)))
    (h2 : IsMaj3 (fun p => decide (s.replicas p = ⟨e, v2⟩))) :
    v1 = v2 := by
  sorry

/-- EXERCISE 8.12 (**Non-Vacuity Witness Trace for `storeSpec`**):
Prove `storeSpec` is ALIVE and non-vacuous by constructing an explicit 2-step reachable trace
`StoreState.init →[write q01 1 42]→ s1 →[commit 1 42]→ s2` reaching `s2.committed = some (1, 42)`! -/
theorem storeSpec_non_vacuous_commit_42 :
    ∃ s2 : StoreState, SpecReach storeSpec s2 ∧ s2.committed = some (1, 42) := by
  sorry

/-- Executable 3-node config store step function for kernel-decidable trace auditing. -/
def execStoreStep (s : StoreState) : StoreAct → Option StoreState
  | .write q e v =>
    if cluster3.length < 2 * cluster3.countP q &&
       cluster3.all (fun p => !q p || (s.replicas p).epoch < e) then
      some { s with replicas := fun p => if q p then ⟨e, v⟩ else s.replicas p }
    else none
  | .commit e v =>
    if cluster3.length < 2 * cluster3.countP (fun p => decide (s.replicas p = ⟨e, v⟩)) &&
       (match s.committed with | none => true | some (ce, _) => ce ≤ e) then
      some { s with committed := some (e, v) }
    else none

/-- EXERCISE 8.13 (**Executable Refinement — Soundness of `execStoreStep`**):
Whenever `execStoreStep s a = some s'`, the relational transition `StoreStep s a s'` holds! -/
theorem execStoreStep_sound (s s' : StoreState) (a : StoreAct)
    (hExec : execStoreStep s a = some s') :
    StoreStep s a s' := by
  sorry

/-- EXERCISE 8.14 (**Pure-Kernel `decide` Trace Audit**):
Verify by `decide` (zero `sorry`, zero axioms!) a 3-step execution on `execStoreStep`:
1. Write `(1, 42)` to quorum `{0, 1}` succeeds,
2. Commit `(1, 42)` succeeds,
3. Stale write `(1, 99)` to quorum `{1, 2}` is REJECTED (`none`) because replica `1` already has epoch `1`! -/
theorem execStoreStep_stale_write_rejected :
    let q01 : Fin 3 → Bool := fun p => p.val < 2
    let q12 : Fin 3 → Bool := fun p => 0 < p.val
    (do
      let s1 ← execStoreStep StoreState.init (.write q01 1 42)
      let s2 ← execStoreStep s1 (.commit 1 42)
      pure (s2.committed == some (1, 42) && (execStoreStep s2 (.write q12 1 99)).isNone)) = some true := by
  sorry

end DistributedSystemsPatterns
