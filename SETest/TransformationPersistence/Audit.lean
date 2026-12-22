/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.TransformationPersistence.Audit

set_option autoImplicit false

/-!
# Audit Checks

Reordering (`RO`) preserves identity and cloning (`CL`) breaks it. `CL` must
change composition or arrangement, so an observer that sees every `CL` step must
see both; `RO` may change arrangement, so such an observer is not sound. No
observer is both, in the maximal model.
-/

namespace SETest.TransformationPersistence.Audit

open SE.Persistence SE.Transformation SE.TransformationPersistence

/-- `RO` preserves identity, `CL` breaks it, every other operator is ignored. -/
@[expose] public def reorderPreservesCloneBreaks : Classification OperatorCode where
  pattern op :=
    if op = OperatorCode.RO then some .prs
    else if op = OperatorCode.CL then some .brk
    else some .ign
  persist _ := False

/-- No observer is both sound for the classification and sees every `CL` step. -/
theorem no_sound_detecting_observer :
    ¬ ∃ S : List Dimension,
        reorderPreservesCloneBreaks.PresentationSound (dynamicsOf maximalModel)
          (observe maximalModel S) ∧
        ∀ op, reorderPreservesCloneBreaks.IsIdentityBreaking op → ∀ s t, maximalModel.step op s t →
          ¬ AgreesOn maximalModel S s t := by
  rw [exists_sound_detecting_maximal_iff]
  intro h
  obtain ⟨C, hC, hall⟩ := h OperatorCode.CL (by decide)
  simp [requirements] at hC
  subst hC
  exact hall Dimension.arrangement (by simp) OperatorCode.RO (by decide) (by decide)

end SETest.TransformationPersistence.Audit
