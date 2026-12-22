/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.TransformationPersistence.Observer

set_option autoImplicit false

/-!
# Auditing Observers

SE.TransformationPersistence.Audit

`SE.TransformationPersistence.Observer` characterizes, in the maximal model,
when an `S`-observer is sound for a classification and when it sees every step
of every breaking operator. Soundness pushes `S` away from the footprints of
preserving operators; seeing breaks needs a whole required clause of each
breaking operator inside `S`. This module states when both hold at once.

An observer that is both sound and sees every break exists exactly when every
breaking operator has a required clause that avoids the footprint of every
preserving operator (`exists_sound_detecting_maximal_iff`). The canonical
observer, every dimension outside the preserving footprints, is then a witness.

So whether a classification can be audited at the level of dimensions is a
property of the classification and the taxonomy alone. Over the actual
taxonomy, the Alloy model `observer_audit.als` lists the 85 ordered pairs of
operators for which declaring one preserving makes the other's breaks invisible
to every sound observer.

Scope: the maximal model. A state model with stronger effect laws may admit
more sound observers.
-/

namespace SE.TransformationPersistence

open SE.Persistence SE.Transformation

@[expose] public section

-- RR.DEFINES: TP.THM.EXISTS_SOUND_DETECTING_MAXIMAL_IFF
/-- In the maximal model, some observer is sound for `c` and sees every step of
every breaking operator exactly when every breaking operator has a required
clause that avoids the footprint of every preserving operator. -/
theorem exists_sound_detecting_maximal_iff (c : Classification OperatorCode) :
    (∃ S : List Dimension,
        c.PresentationSound (dynamicsOf maximalModel) (observe maximalModel S) ∧
        ∀ op, c.IsIdentityBreaking op → ∀ s t, maximalModel.step op s t →
          ¬ AgreesOn maximalModel S s t) ↔
      ∀ op, c.IsIdentityBreaking op → ∃ C, C ∈ requirements op ∧
        ∀ d, d ∈ C → ∀ op', c.IsIdentityPreserving op' → d ∉ footprint op' := by
  constructor
  · rintro ⟨S, hsound, hdet⟩ op hop
    have hdisj := (presentationSound_observe_maximal_iff c S).1 hsound
    obtain ⟨C, hC, hCS⟩ := (detectsBreaks_maximal_iff c S).1 hdet op hop
    exact ⟨C, hC, fun d hd op' hop' => hdisj op' hop' d (hCS d hd)⟩
  · intro h
    classical
    let S := referenceDimensions.filter
      (fun d => decide (∀ op', c.IsIdentityPreserving op' → d ∉ footprint op'))
    have hmem : ∀ d, d ∈ S ↔ ∀ op', c.IsIdentityPreserving op' → d ∉ footprint op' := by
      intro d
      simp [S, List.mem_filter, referenceDimensions_complete d]
    refine ⟨S, ?_, ?_⟩
    · exact (presentationSound_observe_maximal_iff c S).2
        fun op' hop' d hd => (hmem d).1 hd op' hop'
    · refine (detectsBreaks_maximal_iff c S).2 fun op hop => ?_
      obtain ⟨C, hC, hall⟩ := h op hop
      exact ⟨C, hC, fun d hd => (hmem d).2 (hall d hd)⟩

end

end SE.TransformationPersistence
