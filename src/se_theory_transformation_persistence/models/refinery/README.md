# Refinery Models

Partial models for exploring transformation persistence
using [Refinery](https://refinery.tools/).

The models are run and checked by
[se-formal-model-kit-java](https://github.com/structural-explainability/se-formal-model-kit-java)
(0.2.0 or later). This folder holds only problems, scenarios, and expected outcomes;
it contains no runner or fetch code.

## Purpose

The Alloy model asks, over the actual taxonomy, when one observer can be both sound
for a classification and see every step of every breaking operator,
for fully stated classifications, and lists the 85 ordered pairs of operators that conflict.

A classification is usually designed a few decisions at a time.
Refinery leaves every operator's classification and the observer unknown,
so tasks can decide some operators and ask what the others must be
for the classification to stay auditable.

## Getting Started

From the repository root, with Java 25 or later (the Alloy model needs only Java 21):

```shell
curl -fsSL -o se-formal-model-kit-java.jar https://github.com/structural-explainability/se-formal-model-kit-java/releases/latest/download/se-formal-model-kit-java.jar
java -jar se-formal-model-kit-java.jar check
```

Regenerate the taxonomy module after the se-theory-transformation dependency changes
(after `lake build`):

```shell
uv run python src/se_theory_transformation_persistence/models/alloy/generate_taxonomy.py refinery > src/se_theory_transformation_persistence/models/refinery/taxonomy.refinery
```

## Files

| File | Purpose |
| ---- | ------- |
| [taxonomy.refinery](taxonomy.refinery) | Generated module: 11 dimensions, 17 operators with footprints, 19 required clauses. Do not edit by hand. |
| [classification_design.problem](classification_design.problem) | Classification and observer left unknown; soundness and break detection as error predicates. |

## Interpretation

| Class or relation | Meaning |
| ----------------- | ------- |
| `Dim`, `Op`, `Clause` | Dimensions, operator codes, required-change clauses (`TR.DEF.FOOTPRINT`, `TR.DEF.REQUIREMENTS`). |
| `preserving`, `breaking` | The classification; an operator may be neither. |
| `sees` | The dimensions the observer sees. |
| `unsound` | A seen dimension in a preserving operator's footprint (`TP.THM.PRESENTATION_SOUND_OBSERVE_MAXIMAL_IFF`). |
| `undetected` | A breaking operator none of whose clauses is wholly seen (`TP.THM.DETECTS_BREAKS_MAXIMAL_IFF`). |

## Findings

**Theoretical finding.**
Pairwise conflicts do not suffice to keep a classification auditable.
CP has two required clauses, {referentPopulation, representationPopulation} and {lineage}.
BR's footprint (lineage) hits only the second; SP's footprint (which includes referentPopulation)
hits only the first. So neither BR nor SP alone blocks CP, and neither pair is among the 85
pairwise conflicts, but declaring both preserving leaves no clause of CP that a sound observer
can see. This follows directly from the criterion proved in Lean
(`exists_sound_detecting_maximal_iff`), which quantifies over all preserving operators at once.

**Computational evidence.**
All nine tasks were observed as predicted, with expected outcomes written before the first run.

| Decisions | CP (or other) breaking |
| --------- | ---------------------- |
| none | an auditable classification exists |
| RO preserving | CL breaking `unsatisfiable` (a pairwise conflict) |
| BR preserving | CP breaking `success` |
| SP preserving | CP breaking `success` |
| BR and SP preserving | CP breaking `unsatisfiable`; CP not breaking `success` |
| MG preserving | AT breaking `unsatisfiable` (MG's footprint is every dimension) |

Propagation alone does not derive that CP cannot be breaking:
the conditions are error predicates, checked rather than propagated.

On the first run the three `unsatisfiable` tasks reached the 60-second limit and reported `timeout`,
which the kit does not count as unsatisfiable.
With every operator's classification free, the generator must exhaust roughly 3^17 classifications
before it can report that none works.
The tasks now set undecided operators to neither. This is a sound reduction:
classifying an operator only adds constraints, so an auditable completion exists
exactly when the one with undecided operators set to neither is auditable.
Each task's note records this. A propagation rule for the soundness condition was added at the same time.

**Consequence.**
A classification built up by checking each new decision against each earlier one
can lose dimension-level auditability without any pairwise warning.
The full criterion has to be rechecked as decisions accumulate.

**Proved in Lean since** (`SE.TransformationPersistence.Blocking`).
An inclusion-minimal blocking set has at most as many members as the blocked operator
has required clauses (`TP.THM.MINIMAL_BLOCKING_LENGTH_LE`), and checking every set of at most
`n` decisions suffices exactly when no inclusion-minimal blocking set is larger
(`TP.THM.KWISE_COMPLETE_IFF`). No operator has more than two required clauses,
so pairs suffice for the actual taxonomy (`TP.THM.MINIMAL_BLOCKING_LENGTH_LE_TWO`),
and {BR, SP} against CP is the only joint conflict among operators other than the blocked one
(`TP.THM.MINIMAL_BLOCKING_AVOIDING_IFF`). The 85 pairwise conflicts are recounted by kernel
evaluation (`TP.THM.PAIRWISE_CONFLICTS_LENGTH`); this shares the taxonomy source with the
generated module, so it corroborates the encoding, not the taxonomy.

## Retrospective and Prospective Readings

Retrospectively, a stated classification is audited as the Alloy model does.
Prospectively, a classification under design is a partial model,
and the same criterion, applied to its completions, says which undecided operators
are forced. The judgments transfer unchanged.

## Limitations

- The maximal model only, as in the Alloy model.
- Results are the generator's report, not proofs; the criterion itself is proved in Lean.
- Unsatisfiability needed a reduction justified by monotonicity; without it the generator
  timed out. Refinery's generator is a search procedure, and on large unconstrained spaces
  it may not settle `unsatisfiable` questions that a SAT-based tool such as Alloy settles.
- The taxonomy module is generated from the Lean source by the same parser as the Alloy block.
  A parsing error would affect both.

## Open Questions

1. **Joint conflicts as data.** The Alloy model lists the 85 pairwise conflicts.
   Whether the minimal jointly conflicting sets of preserving operators
   (such as {BR, SP} against CP) should be listed too, as guidance for classification design,
   is for review.
   *Update:* the Lean results above settle the list for the current taxonomy ({BR, SP} against CP
   is the only one). Whether to add it to the models is still for review.
