# Changelog

<!-- markdownlint-disable MD024 -->

All notable changes to this project will be documented in this file.

The format is based on **[Keep a Changelog](https://keepachangelog.com/en/1.1.0/)**
and this project adheres to **[Semantic Versioning](https://semver.org/spec/v2.0.0.html)**.

---

## [Unreleased]

---

## [0.5.0] - 2026-12-29

### Changed

- Updated Transformation to v0.7.0 and Persistence to v0.11.0. Proofs in
  `Observer` follow the new order of the `Generated` cases.
- Updated Lean to v4.37.1 in the library and `lint/`, with Batteries v4.37.0
  in `lint/`. Batteries has no v4.37.1 tag.
- The lint driver imports `Batteries.Linter` in place of the deprecated
  `Batteries.Tactic.Lint`, and no longer has a `module` header, which hid
  theorem proofs from the linters. The list of linters is unchanged. One of
  them, `unusedHavesSuffices`, finds nothing at present, because Batteries has
  turned its test off.
- Updated the shared project files with `pup-up`.
- Docs deployment uses no caches, so that old files are never published.
- The release procedure no longer waits for the docs deployment before tagging.

---

## [0.4.0] - 2026-12-28

### Added

- Leanguish pages on the documentation site, one for each Lean file,
  updated after every push.
- Introduction and recommended starting points for the Leanguish pages,
  in `reference/leanguish.toml`.

### Changed

- Uses Persistence v0.10.0.

---

## [0.3.0] - 2026-12-22

### Added

- **Refinery models** (`src/se_theory_transformation_persistence/models/refinery/`):
  auditability of a classification while it is being designed, over the actual
  taxonomy. Checked by se-formal-model-kit-java 0.2.0 or later; needs Java 25 or later.
  - **Theoretical finding:** pairwise operator conflicts do not suffice.
    Declaring BR and SP preserving forbids CP from being breaking in any
    auditable classification, though neither alone does and the pair is not
    among the 85 pairwise conflicts: together their footprints hit both of CP's
    required clauses. This follows from `exists_sound_detecting_maximal_iff`;
    the pairwise list is not a substitute for the criterion.
  - **Computational evidence:** all nine tasks observed as predicted, with
    expected outcomes written before the first run. On the first run the three
    unsatisfiable tasks timed out at 60 s; they pass after a sound reduction
    (undecided operators set to neither, since classifying only adds
    constraints) recorded in each task's note.
  - **Consequence:** a classification built up by pairwise checks can lose
    auditability without any pairwise warning; the full criterion must be
    rechecked as decisions accumulate.
- `generate_taxonomy.py refinery` writes the same taxonomy as a Refinery module
  (`models/refinery/taxonomy.refinery`); its default Alloy output is unchanged.
- **Jointly blocking sets** (`SE.TransformationPersistence.Blocking`): when commitments
  that are each compatible with an alternative eliminate it together.
  - **General layer**, over any relation between commitments and the clauses that keep an
    alternative open: blocking and inclusion-minimal blocking sets; every member of an
    inclusion-minimal blocking set hits a clause no other member hits, so such a set has at
    most as many members as there are clauses, and the bound is attained; every finite
    blocking set contains an inclusion-minimal one; checking every set of at most `n`
    commitments suffices exactly when no inclusion-minimal blocking set is larger, and
    always when there are at most `n` clauses; inclusion-minimal is not minimum cardinality.
  - **Auditability instance:** in the maximal model, some observer is sound and sees every
    step of a breaking operator exactly when the preserving operators do not block it, and
    auditability decomposes into one such condition per breaking operator.
  - **Actual taxonomy**, by kernel evaluation: 85 ordered pairwise conflicts, matching the
    Alloy record; at most two required clauses per operator, so at most two members in any
    inclusion-minimal blocking set; {BR, SP} against CP is the only joint conflict among
    operators other than the blocked one.
  - 5 predicates and 22 theorems registered (`TP.DEF.*`, `TP.THM.*`); SETest checks the
    {BR, SP} example on observers directly and a three-clause example that no pair reveals.
  - The Refinery README cites the results and updates its open question on joint conflicts.

### Changed

- Depends on se-theory-persistence `v0.8.0` (was `v0.7.0`) and uses its renamed
  `Classification.IsIdentityPreserving` and `Classification.IsIdentityBreaking`.
  This repository's own Lean names, theorem statements up to those renames, and citation IDs are unchanged.

---

## [0.2.0] - 2026-12-19

### Highlights

- **When can an observer audit a classification?** In the maximal model, one
  observer is both sound and sees every step of every breaking operator exactly
  when each breaking operator has a required clause outside every preserving
  footprint, proved in Lean. Over the actual taxonomy, 85 of the 272 ordered
  operator pairs conflict; declaring `MG` or `RV` preserving blocks every break.

### Added

- `SE.TransformationPersistence.Audit`: `exists_sound_detecting_maximal_iff`.
- `SETest.TransformationPersistence.Audit`: with reordering preserving and
  cloning breaking, no observer is both sound and sees every cloning step.
- **Alloy model** (`src/se_theory_transformation_persistence/models/alloy/`):
  `observer_audit.als` checks the characterization over every classification
  and observer, and lists the conflicting operator pairs. `generate_taxonomy.py`
  writes its taxonomy data from the Lean source. Checked by
  `se-formal-model-kit-java`.
- `ci-formal-models.yml`: checks the Alloy scenarios on push and pull request.

### Changed

- Standing rules moved from `DOUBTS.md` (Register 3, entries marked
  STANDING RULES) to a new `DECISIONS.md`, following the SE Research Doubts
  Standard: doubts record open questions, decisions record standing rules.
  Entries are renumbered `SR-001` onward; their text is unchanged, with
  Concern, Current Knowledge, and Standing Rules headed Context, Basis, and
  Rules. `DOUBTS.md` Register 3 now points to `DECISIONS.md`.

### Updated

- Updated the Lean toolchain (see `lean-toolchain`).
- `rel.ps1`: added `lake clean`, `CITATION.cff` validation, and Markdown lint.
- `ci-lean.yml`: added `CITATION.cff` validation, SE manifest validation,
  Markdown lint, and cancellation of superseded runs on the same branch.
- `leanchecker` and the axiom audit are skipped in this repo because it
  depends on other SE theory packages. A source scan for `axiom`
  declarations and `native_decide` runs instead.
- moved out lint/
- minor documentation updates
- partial uvx pup-up of supporting files
- clarifications
- Updated license notice.
- Added headers to Lean files.
- updated available GitHub action versions
- updated lakefile dep versions

---

## [0.1.1] - 2026-10-24

### Updated

- Clarified the unresolved application-level interpretation bridge
  between observed operations, Transformation dimensions, and
  warranted referent identity.
- Updated to newer lake dependency versions
- Updated some GitHub action dependency versions
- Updated minor annotations
- Added new items to reference/

---

## [0.1.0] - 2026-10-16

### Added

- Initial Lean 4 formalization of the Transformation–Persistence bridge under `SE.TransformationPersistence`.
- `Lift` module for classification lifting along Transformation's family and kind taxonomy.
- `Observer` module connecting Transformation effect dimensions with Persistence presentations and observational soundness.
- `Conformance` module with regression guards for classification lifting.
- Dependencies on Transformation and Persistence.
- Public Lean import surface, reference registries, citation identifiers, and Lean tests.
- Repository manifest, CI workflows, and generated documentation infrastructure.

---

## Notes on versioning and releases

- We use **SemVer**:
  - **MAJOR** - breaking changes
  - **MINOR** - backward-compatible additions
  - **PATCH** - fixes, documentation, tooling
- Versions are driven by git tags.
- Tag `vX.Y.Z` to release.
- During `0.x` development, breaking formal-surface changes
  may occur in a **MINOR** release.

## Release Procedure (Required)

Follow these steps exactly when creating a new release.

### Optional: One-Time Zenodo Authorization

1. Sign in to Zenodo.
2. Open your profile menu in the upper-right.
3. Select GitHub.
4. Click Sync now.
5. Find structural-explainability/ this repo.
6. Turn on the repository toggle/slider.
7. Refresh the page and confirm it appears as enabled.
8. Zenodo will ingest future GitHub Releases from this repo.

### Task 1. Update release metadata (manual edits)

1.1. `CITATION.cff`: update version and date-released
1.2. `lakefile.toml`: update version
1.3. `CHANGELOG.md`: add section, move unreleased entries, update links
1.4. `pyproject.toml`: update version (near top of the file)

### Task 2. Set Up and Validate

Recommended on Windows. Keep tools updated and check Markdown (requires extra tooling).

```shell
git update-git-for-windows
uv self update
uvx pup-clean@latest
uvx pup-clean@latest --delete
npx markdownlint-cli2 --fix
```

Required. Update GitHub Actions and
pin all action references to specific vx.y.z SHAs.
Then audit the resulting GitHub configuration
for security findings.
Informational/ignored and some suppressed are fine.

```shell
uvx gha-tools@latest autoupdate --pin=all -s specific --write .github/workflows
uvx zizmor@latest .github/
```

Always last. Get situated for release.
If Mac/linux, use `bash sit.sh`.

```shell
./rel.ps1
./sit.ps1
uvx cffconvert --validate
uvx --with packaging validate-pyproject pyproject.toml
uvx se-manifest-schema validate-manifest --strict
```

Review all generated and modified files before committing.

### Task 3. Commit and Push

```shell
git add -A
git commit -m "Prep X.Y.Z"
git push -u origin main
```

Verify that all required GitHub Actions complete successfully.

### Task 4. Tag and Push the Release

Verify that every workflow except Docs Deploy succeeds on GitHub.
Do not wait for Docs Deploy. It publishes pages and does not check the theory.
Look at it after tagging, and fix any problem in a later commit.

After the required GitHub Actions succeed:

```shell
git tag vX.Y.Z -m "X.Y.Z"
git push origin vX.Y.Z
```

## Only As Needed (delete a tag)

```shell
git tag -d vX.Y.Z
git push origin :refs/tags/vX.Y.Z
```

## Links

[Unreleased]: https://github.com/structural-explainability/se-theory-transformation-persistence/compare/v0.5.0...HEAD
[0.5.0]: https://github.com/structural-explainability/se-theory-transformation-persistence/releases/tag/v0.5.0
[0.4.0]: https://github.com/structural-explainability/se-theory-transformation-persistence/releases/tag/v0.4.0
[0.3.0]: https://github.com/structural-explainability/se-theory-transformation-persistence/releases/tag/v0.3.0
[0.2.0]: https://github.com/structural-explainability/se-theory-transformation-persistence/releases/tag/v0.2.0
[0.1.1]: https://github.com/structural-explainability/se-theory-transformation-persistence/releases/tag/v0.1.1
[0.1.0]: https://github.com/structural-explainability/se-theory-transformation-persistence/releases/tag/v0.1.0
