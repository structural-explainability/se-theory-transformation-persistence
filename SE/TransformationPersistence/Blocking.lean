/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.TransformationPersistence.Audit
public import SE.Transformation.Registry

set_option autoImplicit false

/-!
# Jointly Blocking Sets

SE.TransformationPersistence.Blocking

An alternative survives while at least one of its clauses is untouched. A
commitment *hits* a clause; a set of commitments *blocks* the alternative when
every clause is hit by some member. Commitments that are each compatible with
the alternative can block it together.

## General layer

Over an arbitrary relation `hits` between commitments and clauses and a list
`K` of clauses:

- `Blocks`, `MinimalBlocking` (inclusion-minimal: removing any member stops
  blocking), and `KWiseComplete n` (every blocking set has a blocking subset of
  at most `n` members).
- Every member of an inclusion-minimal blocking set hits a clause that no other
  member hits (`MinimalBlocking.exists_private`), so an inclusion-minimal
  blocking set has at most as many members as there are clauses
  (`MinimalBlocking.length_le`). The bound is attained for every number of
  clauses (`exists_minimalBlocking_length_eq`).
- Every finite blocking set contains an inclusion-minimal one
  (`exists_minimal_sublist`).
- `n`-wise analysis is complete exactly when every inclusion-minimal blocking set
  has at most `n` members (`kwiseComplete_iff`), and it is complete whenever
  there are at most `n` clauses (`kwiseComplete_of_length_le`). Contrapositive:
  a set that blocks while no subset of at most `n` members does requires more
  than `n` clauses (`lt_length_of_jointly_blocking`).
- Inclusion-minimal is not minimum cardinality
  (`exists_minimalBlocking_not_minimum`).

These facts are standard for minimal transversals of a hypergraph (one edge per
clause, the commitments hitting it). They are stated here so the instance below
can use them without further dependencies.

## Auditability instance

Commitments are operators declared preserving; the alternative is a breaking
operator `b` that some sound observer can still detect; its clauses are the
required clauses of `b`; an operator hits a clause when its footprint meets it.
In the maximal model, some observer is sound and sees every step of `b` exactly
when the preserving operators do not block `b`
(`exists_sound_detecting_op_maximal_iff`), and auditability decomposes into one
such condition per breaking operator
(`auditable_iff_forall_exists_sound_detecting_op`).

Over the actual taxonomy: 85 ordered pairwise conflicts
(`pairwiseConflicts_length`), at most two required clauses per operator, so at
most two members in any inclusion-minimal blocking set
(`minimalBlocking_length_le_two`), and exactly one joint conflict:
`{BR, SP}` against `CP` (`minimalBlocking_avoiding_iff`).

Scope: the maximal model, one breaking operator at a time (the decomposition
shows this loses nothing), and the taxonomy of se-theory-transformation.
-/

namespace SE.TransformationPersistence

open SE.Persistence SE.Transformation

@[expose] public section

/-! ## 1. Blocking, in general -/

section General

variable {ι κ : Type} (hits : ι → κ → Prop) (K : List κ)

-- RR.DEFINES: TP.DEF.BLOCKS
/-- Every clause in `K` is hit by some commitment in `S`. -/
def Blocks (S : ι → Prop) : Prop :=
  ∀ k, k ∈ K → ∃ i, S i ∧ hits i k

-- RR.DEFINES: TP.DEF.MINIMAL_BLOCKING
/-- `S` blocks, and removing any one member stops it blocking (inclusion-minimal). -/
def MinimalBlocking (S : ι → Prop) : Prop :=
  Blocks hits K S ∧ ∀ i, S i → ¬ Blocks hits K (fun j => S j ∧ j ≠ i)

-- RR.DEFINES: TP.DEF.KWISE_COMPLETE
/-- Every finite blocking set has a blocking subset of at most `n` members. -/
def KWiseComplete (n : Nat) : Prop :=
  ∀ l : List ι, Blocks hits K (· ∈ l) →
    ∃ l' : List ι, l' ⊆ l ∧ l'.length ≤ n ∧ Blocks hits K (· ∈ l')

variable {hits K}

-- RR.DEFINES: TP.THM.BLOCKS_MONO
/-- A larger set of commitments still blocks. -/
theorem blocks_mono {S T : ι → Prop} (hST : ∀ i, S i → T i) (h : Blocks hits K S) :
    Blocks hits K T :=
  fun k hk => let ⟨i, hi, hik⟩ := h k hk; ⟨i, hST i hi, hik⟩

-- RR.DEFINES: TP.THM.BLOCKS_SINGLETON_IFF
/-- One commitment blocks alone exactly when it hits every clause. -/
theorem blocks_singleton_iff {i : ι} : Blocks hits K (· = i) ↔ ∀ k, k ∈ K → hits i k :=
  ⟨fun h k hk => let ⟨_, hj, hjk⟩ := h k hk; hj ▸ hjk, fun h k hk => ⟨i, rfl, h k hk⟩⟩

-- RR.DEFINES: TP.THM.BLOCKS_EMPTY_IFF
/-- The empty set blocks exactly when there are no clauses. -/
theorem blocks_empty_iff : Blocks hits K (fun _ => False) ↔ K = [] := by
  constructor
  · intro h
    cases K with
    | nil => rfl
    | cons k _ => exact absurd (h k List.mem_cons_self) fun ⟨_, h, _⟩ => h
  · rintro rfl k hk
    exact absurd hk List.not_mem_nil

-- RR.DEFINES: TP.THM.MINIMAL_BLOCKING_NOT_BLOCKS_OF_SUBSET
/-- No proper subset of an inclusion-minimal blocking set blocks. -/
theorem MinimalBlocking.not_blocks_of_subset {S T : ι → Prop} (h : MinimalBlocking hits K S)
    (hTS : ∀ i, T i → S i) {i : ι} (hi : S i) (hTi : ¬ T i) : ¬ Blocks hits K T :=
  fun hT => h.2 i hi (blocks_mono (fun j hj => ⟨hTS j hj, fun e => hTi (e ▸ hj)⟩) hT)

-- RR.DEFINES: TP.THM.MINIMAL_BLOCKING_EXISTS_PRIVATE
/-- Each member of an inclusion-minimal blocking set hits a clause no other member hits. -/
theorem MinimalBlocking.exists_private {S : ι → Prop} (h : MinimalBlocking hits K S)
    {i : ι} (hi : S i) : ∃ k, k ∈ K ∧ hits i k ∧ ∀ j, S j → j ≠ i → ¬ hits j k := by
  refine Classical.byContradiction fun hno => h.2 i hi ?_
  intro k hk
  obtain ⟨j, hj, hjk⟩ := h.1 k hk
  by_cases hji : j = i
  · subst hji
    refine Classical.byContradiction fun hn => hno ⟨k, hk, hjk, fun j' hj' hne hh => ?_⟩
    exact hn ⟨j', ⟨hj', hne⟩, hh⟩
  · exact ⟨j, ⟨hj, hji⟩, hjk⟩

/-- A duplicate-free list whose members each have a private witness in `K` is no longer than `K`. -/
private theorem length_le_of_private {α β : Type} [DecidableEq β] (R : α → β → Prop) :
    ∀ (l : List α) (K : List β), l.Nodup → (∀ x, x ∈ l → ∃ k, k ∈ K ∧ R x k) →
      (∀ x, x ∈ l → ∀ y, y ∈ l → ∀ k, R x k → R y k → x = y) → l.length ≤ K.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: t, K, hnd, hex, hpriv => by
    obtain ⟨hat, hndt⟩ := List.nodup_cons.1 hnd
    obtain ⟨ka, hka, hRa⟩ := hex a List.mem_cons_self
    have ih := length_le_of_private R t (K.erase ka) hndt
      (fun x hx => by
        obtain ⟨k, hk, hRx⟩ := hex x (List.mem_cons_of_mem a hx)
        refine ⟨k, (List.mem_erase_of_ne fun e => ?_).2 hk, hRx⟩
        subst e
        exact hat (hpriv x (List.mem_cons_of_mem a hx) a List.mem_cons_self k hRx hRa ▸ hx))
      (fun x hx y hy k => hpriv x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) k)
    rw [List.length_erase_of_mem hka] at ih
    have hpos : 0 < K.length := List.length_pos_of_mem hka
    simp only [List.length_cons]
    omega

-- RR.DEFINES: TP.THM.MINIMAL_BLOCKING_LENGTH_LE
/-- An inclusion-minimal blocking set has at most as many members as there are clauses. -/
theorem MinimalBlocking.length_le {l : List ι} (hnd : l.Nodup)
    (h : MinimalBlocking hits K (· ∈ l)) : l.length ≤ K.length := by
  classical
  refine length_le_of_private
    (fun i k => k ∈ K ∧ hits i k ∧ ∀ j, j ∈ l → j ≠ i → ¬ hits j k) l K hnd
    (fun x hx => let ⟨k, hk, hp⟩ := h.exists_private hx; ⟨k, hk, hk, hp⟩) ?_
  intro x _ y hy k hRx hRy
  exact Classical.byContradiction fun hne => hRx.2.2 y hy (Ne.symm hne) hRy.2.1

/-- Every list has a duplicate-free list with the same members. -/
private theorem exists_nodup_same_mem [DecidableEq ι] (l : List ι) :
    ∃ l' : List ι, l'.Nodup ∧ ∀ x, x ∈ l' ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | cons a t ih =>
    obtain ⟨t', hnd, hmem⟩ := ih
    by_cases ha : a ∈ t'
    · refine ⟨t', hnd, fun x => ?_⟩
      rw [hmem, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hx)
        · exact (hmem x).1 ha
        · exact hx
    · refine ⟨a :: t', List.nodup_cons.2 ⟨ha, hnd⟩, fun x => ?_⟩
      rw [List.mem_cons, List.mem_cons, hmem]

-- RR.DEFINES: TP.THM.EXISTS_MINIMAL_SUBLIST
/-- Every finite blocking set contains a duplicate-free inclusion-minimal blocking set. -/
theorem exists_minimal_sublist [DecidableEq ι] {l : List ι} (h : Blocks hits K (· ∈ l)) :
    ∃ l', l' ⊆ l ∧ l'.Nodup ∧ MinimalBlocking hits K (· ∈ l') := by
  obtain ⟨l₀, hnd₀, hmem₀⟩ := exists_nodup_same_mem l
  have key : ∀ n (m : List ι), m.length ≤ n → m.Nodup → Blocks hits K (· ∈ m) →
      ∃ l', l' ⊆ m ∧ l'.Nodup ∧ MinimalBlocking hits K (· ∈ l') := by
    intro n
    induction n with
    | zero =>
      intro m hlen hnd hb
      refine ⟨m, fun _ hx => hx, hnd, hb, fun i hi => ?_⟩
      exact absurd (List.length_pos_of_mem hi) (by omega)
    | succ n ih =>
      intro m hlen hnd hb
      by_cases hmin : ∀ i, i ∈ m → ¬ Blocks hits K (fun j => j ∈ m ∧ j ≠ i)
      · exact ⟨m, fun _ hx => hx, hnd, hb, hmin⟩
      · obtain ⟨i, hi, hbi⟩ : ∃ i, i ∈ m ∧ Blocks hits K (fun j => j ∈ m ∧ j ≠ i) :=
          Classical.byContradiction fun hno => hmin fun i hi hb' => hno ⟨i, hi, hb'⟩
        let m' := m.filter (fun j => j ≠ i)
        have hmem' : ∀ j, j ∈ m' ↔ j ∈ m ∧ j ≠ i := fun j => by simp [m']
        have hlt : m'.length < m.length :=
          List.length_filter_lt_length_iff_exists.2 ⟨i, hi, by simp⟩
        obtain ⟨l', hsub, hnd', hmin'⟩ := ih m' (by omega) (hnd.filter _)
          (blocks_mono (fun j hj => (hmem' j).2 hj) hbi)
        exact ⟨l', fun x hx => ((hmem' x).1 (hsub hx)).1, hnd', hmin'⟩
  obtain ⟨l', hsub, hnd', hmin⟩ := key l₀.length l₀ (Nat.le_refl _) hnd₀
    (blocks_mono (fun j hj => (hmem₀ j).2 hj) h)
  exact ⟨l', fun x hx => (hmem₀ x).1 (hsub hx), hnd', hmin⟩

-- RR.DEFINES: TP.THM.KWISE_COMPLETE_OF_LENGTH_LE
/-- With at most `n` clauses, every finite blocking set has a blocking subset of at most `n` members. -/
theorem kwiseComplete_of_length_le [DecidableEq ι] {n : Nat} (hK : K.length ≤ n) :
    KWiseComplete hits K n := by
  intro l hl
  obtain ⟨l', hsub, hnd, hmin⟩ := exists_minimal_sublist hl
  exact ⟨l', hsub, Nat.le_trans (hmin.length_le hnd) hK, hmin.1⟩

-- RR.DEFINES: TP.THM.KWISE_COMPLETE_IFF
/-- `n`-wise analysis is complete exactly when every inclusion-minimal blocking set has at most `n` members. -/
theorem kwiseComplete_iff [DecidableEq ι] {n : Nat} :
    KWiseComplete hits K n ↔
      ∀ l : List ι, l.Nodup → MinimalBlocking hits K (· ∈ l) → l.length ≤ n := by
  constructor
  · intro hc l hnd hmin
    obtain ⟨l', hsub, hlen, hb⟩ := hc l hmin.1
    have hll' : l ⊆ l' := fun i hi => Classical.byContradiction fun hni =>
      hmin.not_blocks_of_subset (T := (· ∈ l')) (fun j hj => hsub hj) hi hni hb
    exact Nat.le_trans (hnd.length_le_of_subset hll') hlen
  · intro h l hl
    obtain ⟨l', hsub, hnd, hmin⟩ := exists_minimal_sublist hl
    exact ⟨l', hsub, h l' hnd hmin, hmin.1⟩

-- RR.DEFINES: TP.THM.KWISE_COMPLETE_ONE_IFF
/--
With at least one clause, pairwise analysis is complete exactly when every
finite blocking set contains a member that blocks alone.
-/
theorem kwiseComplete_one_iff (hK : K ≠ []) :
    KWiseComplete hits K 1 ↔
      ∀ l : List ι, Blocks hits K (· ∈ l) → ∃ i, i ∈ l ∧ Blocks hits K (· = i) := by
  constructor
  · intro hc l hl
    obtain ⟨l', hsub, hlen, hb⟩ := hc l hl
    match l', hsub, hlen, hb with
    | [], _, _, hb =>
      exact absurd (blocks_empty_iff.1 (blocks_mono (fun _ h => absurd h List.not_mem_nil) hb)) hK
    | [i], hsub, _, hb =>
      exact ⟨i, hsub List.mem_cons_self, blocks_mono (fun j hj => by simpa using hj) hb⟩
    | _ :: _ :: _, _, hlen, _ => exact absurd hlen (by simp)
  · intro h l hl
    obtain ⟨i, hi, hb⟩ := h l hl
    exact ⟨[i], fun x hx => by simp at hx; exact hx ▸ hi, by simp,
      blocks_mono (fun j hj => by simpa using hj) hb⟩

-- RR.DEFINES: TP.THM.LT_LENGTH_OF_JOINTLY_BLOCKING
/--
If a set blocks while none of its subsets with at most `n` members does, there
are more than `n` clauses.
-/
theorem lt_length_of_jointly_blocking [DecidableEq ι] {n : Nat} {l : List ι}
    (hl : Blocks hits K (· ∈ l))
    (hno : ∀ l' : List ι, l' ⊆ l → l'.length ≤ n → ¬ Blocks hits K (· ∈ l')) :
    n < K.length := by
  refine Nat.lt_of_not_le fun hK => ?_
  obtain ⟨l', hsub, hlen, hb⟩ := kwiseComplete_of_length_le hK l hl
  exact hno l' hsub hlen hb

-- RR.DEFINES: TP.THM.EXISTS_MINIMAL_BLOCKING_LENGTH_EQ
/--
The bound is attained: with `n` clauses, each hit by exactly one of `n`
commitments, all `n` commitments form an inclusion-minimal blocking set.
-/
theorem exists_minimalBlocking_length_eq (n : Nat) :
    MinimalBlocking (fun i k : Fin n => i = k) (List.finRange n) (· ∈ List.finRange n) ∧
      (List.finRange n).length = n :=
  ⟨⟨fun k _ => ⟨k, List.mem_finRange k, rfl⟩,
    fun i _ hb => let ⟨_, ⟨_, hne⟩, hj⟩ := hb i (List.mem_finRange i); hne hj⟩,
   List.length_finRange⟩

/-- Commitment `0` hits both clauses; `1` hits clause `0`; `2` hits clause `1`. -/
def threeOverTwo (i : Fin 3) (k : Fin 2) : Prop :=
  i = 0 ∨ (i = 1 ∧ k = 0) ∨ (i = 2 ∧ k = 1)

-- RR.DEFINES: TP.THM.EXISTS_MINIMAL_BLOCKING_NOT_MINIMUM
/--
Inclusion-minimal is not minimum cardinality: `{0}` and `{1, 2}` are both
inclusion-minimal blocking sets.
-/
theorem exists_minimalBlocking_not_minimum :
    MinimalBlocking threeOverTwo [0, 1] (· ∈ [(0 : Fin 3)]) ∧
      MinimalBlocking threeOverTwo [0, 1] (· ∈ [(1 : Fin 3), 2]) := by
  refine ⟨⟨fun k _ => ⟨0, by simp, Or.inl rfl⟩, fun i hi hb => ?_⟩,
    ⟨fun k hk => ?_, fun i hi hb => ?_⟩⟩
  · obtain ⟨j, ⟨hj, hne⟩, _⟩ := hb 0 (by simp)
    simp at hi hj
    exact hne (hj.trans hi.symm)
  · simp at hk
    rcases hk with rfl | rfl
    · exact ⟨1, by simp, by simp [threeOverTwo]⟩
    · exact ⟨2, by simp, by simp [threeOverTwo]⟩
  · simp at hi
    rcases hi with rfl | rfl
    · obtain ⟨j, ⟨hj, hne⟩, hjk⟩ := hb 0 (by simp)
      simp at hj
      rcases hj with rfl | rfl
      · exact hne rfl
      · simp [threeOverTwo] at hjk
    · obtain ⟨j, ⟨hj, hne⟩, hjk⟩ := hb 1 (by simp)
      simp at hj
      rcases hj with rfl | rfl
      · simp [threeOverTwo] at hjk
      · exact hne rfl

end General

/-! ## 2. Blocking a breaking operator -/

-- RR.DEFINES: TP.DEF.HITS_CLAUSE
/-- The footprint of `op` meets the clause `C`. -/
def HitsClause (op : OperatorCode) (C : List Dimension) : Prop :=
  ∃ d, d ∈ C ∧ d ∈ footprint op

instance (op : OperatorCode) (C : List Dimension) : Decidable (HitsClause op C) :=
  inferInstanceAs (Decidable (∃ d, d ∈ C ∧ d ∈ footprint op))

-- RR.DEFINES: TP.DEF.BLOCKS_OP
/-- The operators in `S` together hit every required clause of `b`. -/
def BlocksOp (S : OperatorCode → Prop) (b : OperatorCode) : Prop :=
  Blocks HitsClause (requirements b) S

-- RR.DEFINES: TP.THM.NOT_BLOCKS_OP_IFF
/-- `S` fails to block `b` exactly when some required clause of `b` avoids every footprint in `S`. -/
theorem not_blocksOp_iff (S : OperatorCode → Prop) (b : OperatorCode) :
    ¬ BlocksOp S b ↔
      ∃ C, C ∈ requirements b ∧ ∀ d, d ∈ C → ∀ op, S op → d ∉ footprint op := by
  constructor
  · intro h
    refine Classical.byContradiction fun hno => h fun C hC => ?_
    refine Classical.byContradiction fun hnh => hno ⟨C, hC, fun d hd op hop hfp => ?_⟩
    exact hnh ⟨op, hop, d, hd, hfp⟩
  · rintro ⟨C, hC, hall⟩ hb
    obtain ⟨op, hop, d, hd, hfp⟩ := hb C hC
    exact hall d hd op hop hfp

-- RR.DEFINES: TP.THM.EXISTS_SOUND_DETECTING_OP_MAXIMAL_IFF
/--
In the maximal model, some observer is sound for `c` and sees every step
of `b` exactly when the preserving operators of `c` do not block `b`.
-/
theorem exists_sound_detecting_op_maximal_iff (c : Classification OperatorCode)
    (b : OperatorCode) :
    (∃ S : List Dimension,
        c.PresentationSound (dynamicsOf maximalModel) (observe maximalModel S) ∧
        ∀ s t, maximalModel.step b s t → ¬ AgreesOn maximalModel S s t) ↔
      ¬ BlocksOp c.IsIdentityPreserving b := by
  rw [not_blocksOp_iff]
  constructor
  · rintro ⟨S, hsound, hdet⟩
    have hdisj := (presentationSound_observe_maximal_iff c S).1 hsound
    obtain ⟨C, hC, hCS⟩ := (maximalModel_breaks_agreementOn_iff b S).1 hdet
    exact ⟨C, hC, fun d hd op hop => hdisj op hop d (hCS d hd)⟩
  · rintro ⟨C, hC, hall⟩
    classical
    let S := referenceDimensions.filter
      (fun d => decide (∀ op', c.IsIdentityPreserving op' → d ∉ footprint op'))
    have hmem : ∀ d, d ∈ S ↔ ∀ op', c.IsIdentityPreserving op' → d ∉ footprint op' := by
      intro d
      simp [S, List.mem_filter, referenceDimensions_complete d]
    refine ⟨S, ?_, ?_⟩
    · exact (presentationSound_observe_maximal_iff c S).2
        fun op' hop' d hd => (hmem d).1 hd op' hop'
    · exact (maximalModel_breaks_agreementOn_iff b S).2
        ⟨C, hC, fun d hd => (hmem d).2 (hall d hd)⟩

-- RR.DEFINES: TP.THM.AUDITABLE_IFF_FORALL_NOT_BLOCKS_OP
/-- A classification is auditable exactly when its preserving operators block no breaking operator. -/
theorem auditable_iff_forall_not_blocksOp (c : Classification OperatorCode) :
    (∃ S : List Dimension,
        c.PresentationSound (dynamicsOf maximalModel) (observe maximalModel S) ∧
        ∀ op, c.IsIdentityBreaking op → ∀ s t, maximalModel.step op s t →
          ¬ AgreesOn maximalModel S s t) ↔
      ∀ b, c.IsIdentityBreaking b → ¬ BlocksOp c.IsIdentityPreserving b := by
  rw [exists_sound_detecting_maximal_iff]
  exact forall_congr' fun b => imp_congr_right fun _ => (not_blocksOp_iff c.IsIdentityPreserving b).symm

-- RR.DEFINES: TP.THM.AUDITABLE_IFF_FORALL_EXISTS_SOUND_DETECTING_OP
/--
Auditability decomposes by breaking operator: one observer serves every
breaking operator exactly when each breaking operator has its own.
-/
theorem auditable_iff_forall_exists_sound_detecting_op (c : Classification OperatorCode) :
    (∃ S : List Dimension,
        c.PresentationSound (dynamicsOf maximalModel) (observe maximalModel S) ∧
        ∀ op, c.IsIdentityBreaking op → ∀ s t, maximalModel.step op s t →
          ¬ AgreesOn maximalModel S s t) ↔
      ∀ b, c.IsIdentityBreaking b → ∃ S : List Dimension,
        c.PresentationSound (dynamicsOf maximalModel) (observe maximalModel S) ∧
        ∀ s t, maximalModel.step b s t → ¬ AgreesOn maximalModel S s t := by
  rw [auditable_iff_forall_not_blocksOp]
  exact forall_congr' fun b => imp_congr_right fun _ =>
    (exists_sound_detecting_op_maximal_iff c b).symm

/-! ## 3. The actual taxonomy -/

/-- `o` alone hits every required clause of `b`. -/
def SingleBlocks (o b : OperatorCode) : Prop :=
  ∀ C, C ∈ requirements b → HitsClause o C

instance (o b : OperatorCode) : Decidable (SingleBlocks o b) :=
  inferInstanceAs (Decidable (∀ C, C ∈ requirements b → HitsClause o C))

/-- `o₁` and `o₂` together hit every required clause of `b`. -/
def PairBlocks (o₁ o₂ b : OperatorCode) : Prop :=
  ∀ C, C ∈ requirements b → HitsClause o₁ C ∨ HitsClause o₂ C

instance (o₁ o₂ b : OperatorCode) : Decidable (PairBlocks o₁ o₂ b) :=
  inferInstanceAs (Decidable (∀ C, C ∈ requirements b → HitsClause o₁ C ∨ HitsClause o₂ C))

/-- `SingleBlocks` is blocking by the one-operator set. -/
theorem singleBlocks_iff (o b : OperatorCode) : SingleBlocks o b ↔ BlocksOp (· = o) b :=
  blocks_singleton_iff.symm

/-- `PairBlocks` is blocking by the two-operator set. -/
theorem pairBlocks_iff (o₁ o₂ b : OperatorCode) :
    PairBlocks o₁ o₂ b ↔ BlocksOp (· ∈ [o₁, o₂]) b := by
  constructor
  · intro h C hC
    rcases h C hC with h1 | h2
    · exact ⟨o₁, by simp, h1⟩
    · exact ⟨o₂, by simp, h2⟩
  · intro h C hC
    obtain ⟨o, ho, hh⟩ := h C hC
    simp at ho
    rcases ho with rfl | rfl
    · exact Or.inl hh
    · exact Or.inr hh

/-- Ordered pairs of distinct operators where declaring the first preserving blocks the second. -/
def pairwiseConflicts : List (OperatorCode × OperatorCode) :=
  referenceOperators.flatMap fun o =>
    (referenceOperators.filter fun b => decide (o ≠ b ∧ SingleBlocks o b)).map fun b => (o, b)

-- RR.DEFINES: TP.THM.PAIRWISE_CONFLICTS_LENGTH
/-- 85 ordered pairwise conflicts, as the Alloy record lists. -/
theorem pairwiseConflicts_length : pairwiseConflicts.length = 85 := by
  decide

-- RR.DEFINES: TP.THM.REQUIREMENTS_LENGTH_LE_TWO
/-- No operator has more than two required clauses. -/
theorem requirements_length_le_two (op : OperatorCode) : (requirements op).length ≤ 2 := by
  cases op <;> decide

-- RR.DEFINES: TP.THM.MINIMAL_BLOCKING_LENGTH_LE_TWO
/-- Every inclusion-minimal blocking set of an operator has at most two members. -/
theorem minimalBlocking_length_le_two (b : OperatorCode) {l : List OperatorCode}
    (hnd : l.Nodup) (h : MinimalBlocking HitsClause (requirements b) (· ∈ l)) :
    l.length ≤ 2 :=
  Nat.le_trans (h.length_le hnd) (requirements_length_le_two b)

-- RR.DEFINES: TP.THM.JOINT_PAIR_IFF
/--
Two operators other than `b`, neither blocking `b` alone, block it together
exactly for `{BR, SP}` against `CP`.
-/
theorem joint_pair_iff (b o₁ o₂ : OperatorCode) :
    (o₁ ≠ b ∧ o₂ ≠ b ∧ ¬ SingleBlocks o₁ b ∧ ¬ SingleBlocks o₂ b ∧ PairBlocks o₁ o₂ b) ↔
      (b = OperatorCode.CP ∧
        ((o₁ = OperatorCode.BR ∧ o₂ = OperatorCode.SP) ∨
          (o₁ = OperatorCode.SP ∧ o₂ = OperatorCode.BR))) := by
  cases b <;> cases o₁ <;> cases o₂ <;> decide

-- RR.DEFINES: TP.THM.MINIMAL_BLOCKING_AVOIDING_IFF
/--
Every inclusion-minimal blocking set of `b` that avoids `b` has one member, or
is `{BR, SP}` against `CP`. The only joint conflict in the taxonomy.
-/
theorem minimalBlocking_avoiding_iff (b : OperatorCode) {l : List OperatorCode}
    (hnd : l.Nodup) (hb : b ∉ l) (h : MinimalBlocking HitsClause (requirements b) (· ∈ l)) :
    l.length ≤ 1 ∨
      (b = OperatorCode.CP ∧ (l = [OperatorCode.BR, OperatorCode.SP] ∨
        l = [OperatorCode.SP, OperatorCode.BR])) := by
  have h2 := minimalBlocking_length_le_two b hnd h
  match l, hnd, hb, h, h2 with
  | [], _, _, _, _ => exact Or.inl (by simp)
  | [_], _, _, _, _ => exact Or.inl (by simp)
  | [o₁, o₂], hnd, hb, h, _ =>
    right
    have hne : o₁ ≠ o₂ := by simp at hnd; exact hnd
    have hb1 : o₁ ≠ b := fun e => hb (by simp [e])
    have hb2 : o₂ ≠ b := fun e => hb (by simp [e])
    have hpair : PairBlocks o₁ o₂ b := (pairBlocks_iff o₁ o₂ b).2 h.1
    have hns1 : ¬ SingleBlocks o₁ b := fun hs => h.2 o₂ (by simp) (blocks_mono
      (fun j hj => by subst hj; exact ⟨by simp, hne⟩) ((singleBlocks_iff o₁ b).1 hs))
    have hns2 : ¬ SingleBlocks o₂ b := fun hs => h.2 o₁ (by simp) (blocks_mono
      (fun j hj => by subst hj; exact ⟨by simp, Ne.symm hne⟩) ((singleBlocks_iff o₂ b).1 hs))
    obtain ⟨hcp, h12⟩ := (joint_pair_iff b o₁ o₂).1 ⟨hb1, hb2, hns1, hns2, hpair⟩
    refine ⟨hcp, ?_⟩
    rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  | _ :: _ :: _ :: _, _, _, _, h2 => exact absurd h2 (by simp)

end

end SE.TransformationPersistence
