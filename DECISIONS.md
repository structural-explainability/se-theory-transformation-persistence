<!-- markdownlint-disable MD024 -->

# Research Decisions

This document records durable decisions for this theory:
design rationale, methodological choices, proof boundaries,
and standing rules for describing results.

Unresolved scientific questions and potential weaknesses
are recorded in [DOUBTS.md](./DOUBTS.md).

---

## Standing Rules

Standing rules are continuing safeguards against misinterpretation
or overclaiming.
They are addressed by documentation practice rather than by additional proofs.

### SR-001. Agreement on Dimensions Is Not Referent Identity

#### Research criterion

Scientific Adequacy

#### Context

A reader might read agreement on observed dimensions as identity.

#### Basis

Distinct referents may agree on all selected dimensions.

#### Rules

1. Do not present agreement on selected dimensions as establishing referent identity.
2. State the state model, classification, and dimension set with every observer result.

### SR-002. Soundness and Completeness

#### Research criterion

Mathematical Correctness

#### Context

A reader might read presentation soundness as unconditional, or completeness as established.

#### Basis

`presentationSound_observe_iff` and `presentationSound_of_disjoint` give soundness under conditions.
`detectsBreaks_maximal_iff` is a model-specific break-detection result.
Presentation completeness and scientific adequacy are not established.

#### Rules

1. State the conditions with every soundness result.
2. Do not present completeness as established.

<!-- markdownlint-enable MD024 -->
