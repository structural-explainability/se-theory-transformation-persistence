# Alloy Models

Executable models for exploring the Transformation–Persistence bridge,
using the [Alloy Analyzer](https://alloytools.org/).

The models are run and checked by
[se-formal-model-kit-java](https://github.com/structural-explainability/se-formal-model-kit-java).
This folder holds models, scenarios, expected outcomes,
and one generator for taxonomy data; it contains no runner or fetch code.
For a general introduction to Alloy,
see the [SE Alloy guide](https://github.com/structural-explainability/.github/blob/main/docs/en/tools/models/alloy.md).

## Getting Started

From the repository root, with Java 21 or later:

```shell
curl -fsSL -o se-formal-model-kit-java.jar https://github.com/structural-explainability/se-formal-model-kit-java/releases/latest/download/se-formal-model-kit-java.jar
java -jar se-formal-model-kit-java.jar check
```

The jar is git-ignored.

## Models

| File | Purpose |
| ---- | ------- |
| [observer_audit.als](observer_audit.als) | When one observer can be both sound for a classification and see every step of every breaking operator. |
| [generate_taxonomy.py](generate_taxonomy.py) | Writes the taxonomy block of `observer_audit.als` from the Lean source of se-theory-transformation, and computes the expected conflict pairs independently. |

| Scenario | Model | Expected |
| -------- | ----- | -------- |
| [observer_audit.toml](scenarios/observer_audit.toml) | `observer_audit.als` | Both properties hold together exactly when each breaking operator has a required clause outside every preserving footprint; 85 ordered operator pairs conflict. |

## Observer Audit

`SE.TransformationPersistence.Observer` characterizes two properties of an
observer that sees a set of dimensions, in the maximal model, separately:

- **sound**: it avoids the footprint of every preserving operator;
- **detects breaks**: it contains a whole required clause of every breaking operator.

The model asks when both can hold at once, over the actual taxonomy
(17 operators, 11 dimensions, 19 required clauses).
The checks quantify over every classification and every observer,
so within this encoding they are exhaustive.

Results (all predicted before the first run):

- An observer that is both sound and detects breaks exists exactly when
  every breaking operator has a required clause that avoids every preserving footprint.
  The observer of every dimension outside the preserving footprints is then a witness.
  Proved in Lean as `exists_sound_detecting_maximal_iff`
  (`SE.TransformationPersistence.Audit`).
- Declaring `MG` or `RV` preserving leaves no sound observer that sees any break:
  their footprints are every dimension.
- Of the 272 ordered pairs of distinct operators,
  85 conflict: declaring the first preserving and the second breaking
  leaves no sound observer that sees every step of the second.
  Alloy and an independent Python computation agree on which 85.
  For example, reordering (`RO`) preserving and cloning (`CL`) breaking conflict,
  because `CL` must change composition or arrangement
  and `RO` may change arrangement.
  `SETest/TransformationPersistence/Audit.lean` proves this case in Lean.
- Some classifications with every operator applicable and some preserving
  are still auditable.

So whether a classification can be audited at the level of dimensions
is a property of the classification and the taxonomy alone,
and the footprint criterion is not a technicality:
a classification that declares a wide-footprint operator preserving
gives up dimension-level detection of breaks.

## Regenerating the Taxonomy Block

After the se-theory-transformation dependency changes:

```shell
lake build
uv run python src/se_theory_transformation_persistence/models/alloy/generate_taxonomy.py
uv run python src/se_theory_transformation_persistence/models/alloy/generate_taxonomy.py conflicts
```

The first prints the taxonomy block to paste into `observer_audit.als`;
the second also prints the conflict count and the `ExpectedConflicts` relation.

## Limitations

- The maximal model only, which assumes just the frame and change laws.
  A state model with stronger effect laws may admit more sound observers.
- Soundness is relative to the supplied classification;
  the model does not say which classification is correct.
- The taxonomy block is pasted, not read at run time;
  it must be regenerated when the Transformation footprints or requirements change.
  The `ExpectedConflicts` check fails if the pasted block and the Python computation disagree,
  provided both are regenerated from the same source.
- Outcomes hold for the model as written; they are evidence, not proof.
  Lean remains authoritative.
