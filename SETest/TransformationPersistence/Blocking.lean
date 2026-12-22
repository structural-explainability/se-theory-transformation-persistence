/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.TransformationPersistence.Blocking

set_option autoImplicit false

/-!
# Blocking Checks

Copying (`CP`) has two required clauses: {referentPopulation,
representationPopulation} and {lineage}. Branching (`BR`) hits only the second,
splitting (`SP`) only the first. Each is compatible with `CP` breaking; together
they leave no clause of `CP` that a sound observer can see.

An abstract example with three clauses shows a conflict that no pair reveals:
three commitments, each hitting one clause, block together while every pair
leaves a clause untouched.
-/

namespace SETest.TransformationPersistence.Blocking

open SE.Persistence SE.Transformation SE.TransformationPersistence

/-- `{BR, SP}` is an inclusion-minimal blocking set of `CP`. -/
theorem br_sp_minimalBlocking_cp :
    MinimalBlocking HitsClause (requirements OperatorCode.CP)
      (· ∈ [OperatorCode.BR, OperatorCode.SP]) := by
  refine ⟨(pairBlocks_iff _ _ _).1 (by decide), fun i hi hb => ?_⟩
  simp at hi
  rcases hi with rfl | rfl
  · have : SingleBlocks OperatorCode.SP OperatorCode.CP :=
      (singleBlocks_iff _ _).2 (blocks_mono (fun j hj => by simp at hj; exact hj.1.resolve_left hj.2) hb)
    exact absurd this (by decide)
  · have : SingleBlocks OperatorCode.BR OperatorCode.CP :=
      (singleBlocks_iff _ _).2 (blocks_mono (fun j hj => by simp at hj; exact hj.1.resolve_right hj.2) hb)
    exact absurd this (by decide)

/-- Preserving operators: `BR` and `SP`, or `BR` only; `CP` breaking. -/
@[expose] public def copyWith (withSplit : Bool) : Classification OperatorCode where
  pattern op :=
    if op = OperatorCode.BR then some .prs
    else if withSplit && op = OperatorCode.SP then some .prs
    else if op = OperatorCode.CP then some .brk
    else some .ign
  persist _ := False

/-- With `BR` alone preserving, some sound observer sees every step of `CP`. -/
theorem cp_detectable_with_br :
    ∃ S : List Dimension,
      (copyWith false).PresentationSound (dynamicsOf maximalModel) (observe maximalModel S) ∧
      ∀ s t, maximalModel.step OperatorCode.CP s t → ¬ AgreesOn maximalModel S s t := by
  rw [exists_sound_detecting_op_maximal_iff, not_blocksOp_iff]
  refine ⟨[Dimension.referentPopulation, Dimension.representationPopulation],
    by simp [requirements], fun d hd op hop => ?_⟩
  have hop' : op = OperatorCode.BR := by
    revert hop
    cases op <;> decide
  subst hop'
  simp at hd
  rcases hd with rfl | rfl <;> decide

/-- With `BR` and `SP` both preserving, no sound observer sees every step of `CP`. -/
theorem cp_undetectable_with_br_sp :
    ¬ ∃ S : List Dimension,
      (copyWith true).PresentationSound (dynamicsOf maximalModel) (observe maximalModel S) ∧
      ∀ s t, maximalModel.step OperatorCode.CP s t → ¬ AgreesOn maximalModel S s t := by
  rw [exists_sound_detecting_op_maximal_iff, Classical.not_not]
  refine blocks_mono (S := (· ∈ [OperatorCode.BR, OperatorCode.SP])) (fun op hop => ?_)
    br_sp_minimalBlocking_cp.1
  simp at hop
  rcases hop with rfl | rfl <;> decide

/-- No operator blocks `PR` jointly: its inclusion-minimal blocking sets avoiding `PR` are singletons. -/
example {l : List OperatorCode} (hnd : l.Nodup) (hb : OperatorCode.PR ∉ l)
    (h : MinimalBlocking HitsClause (requirements OperatorCode.PR) (· ∈ l)) : l.length ≤ 1 := by
  rcases minimalBlocking_avoiding_iff OperatorCode.PR hnd hb h with h1 | ⟨h2, _⟩
  · exact h1
  · exact absurd h2 (by decide)

/-- Three clauses, three commitments: the three block together. -/
example : Blocks (fun i k : Fin 3 => i = k) (List.finRange 3) (· ∈ List.finRange 3) :=
  (exists_minimalBlocking_length_eq 3).1.1

/-- No pair of the three blocks: a joint conflict that pairwise analysis does not reveal. -/
example (i : Fin 3) :
    ¬ Blocks (fun i k : Fin 3 => i = k) (List.finRange 3)
      (fun j => j ∈ List.finRange 3 ∧ j ≠ i) :=
  (exists_minimalBlocking_length_eq 3).1.2 i (List.mem_finRange i)

end SETest.TransformationPersistence.Blocking
