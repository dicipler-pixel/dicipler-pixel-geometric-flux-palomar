# GeometricFlux — Palomar submission package

Palomar Registry submission package for the Lean 4 formalization accompanying
the preprint *From Geometric Flux to Magnetic Charge: A Checked Pauli Curvature
and an Explicit Physical Bridge* (Jeromie Beasley, version 6, 23 November 2026,
Zenodo DOI [10.5281/zenodo.23972187](https://doi.org/10.5281/zenodo.23972187)).

## What is in this repository

- `Challenge.lean` — a self-contained, Mathlib-only statement surface with the
  headline theorems stated with `sorry` (and two definition holes,
  `scalarBundle` and `twoOpenCircleBundle`).
- `Solution.lean` — the same declarations proved from the `GeometricFlux`
  library, with matching names and types.
- `GeometricFlux/` — the curated, non-duplicating proof development:
  - `Pauli/Core.lean`, `Pauli/Clifford.lean`, `Pauli/Spectral.lean`,
    `Pauli.lean` and `Radial.lean` — canonical Pauli matrix, projector,
    curvature, Clifford, spectral and radial-extension API;
  - `Direction.lean`, `SphericalGeometry.lean`, `SphericalAnalysis.lean`,
    `SphericalCurvature.lean` — spherical chart, normalization directions,
    coordinate flux and curvature;
  - `BerryGauge.lean`, `Winding.lean`, `PauliEigenline.lean` — abstract gauge
    law, intrinsic `AddCircle` winding and the two explicit chart sections
    `north`/`south` with their `e^{iφ}` transition and Berry connections;
  - `ScalarCocycle.lean` — scalar-cocycle `VectorBundleCore` constructors and
    two-open unit-circle clutching;
  - `Idempotent.lean`, `Idempotent/Examples.lean` — differentiable
    idempotent-matrix calculus and examples.
- `comparator.json` — the Palomar Comparator configuration listing the 22
  compared theorems and the two Challenge definition holes.
- `formalization.yaml` — v0.4 provenance, authorship, automation, fidelity,
  review and alignment metadata.
- `LICENSE` — MIT licence for this repository snapshot.
- `scripts/`, `test/`, `docbuild/`, `.github/` — copied Palomar template
  verification, metadata validation, documentation and CI scaffolding.

## Verification

Run from the repository root:

```sh
python3 scripts/check-lean-sources.py
python3 scripts/check-palomar-policy.py
lake build
lake build GeometricFlux Solution --wfail
ruby scripts/validate-formalization.rb formalization.yaml
./scripts/verify-comparator.sh
```

The default `lake build` includes `Challenge.lean` and therefore reports the
deliberate statement-only `sorry` warnings for its theorem and definition
holes. `lake build GeometricFlux Solution --wfail` must complete with exit 0
and no diagnostics. `#print axioms` on every declaration in `comparator.json`
reports only `propext`, `Classical.choice` and `Quot.sound`.

## Scope boundaries

The formalized claims concern the explicit degree-one Pauli sphere and its
two-chart data. The package does not formalize an abstract first Chern class or
Chern–Weil comparison, general coordinate/gauge invariance, spatial pullback
degree theory, monopole vector calculus, SU(2) covariance, or any physical
electromagnetic field or magnetic particle. `uN`/`uS` are concrete two-chart
spinor sections; the abstract scalar-cocycle constructor is not identified
with them as a global eigenline bundle. See `formalization.yaml` for the full
scope and fidelity statement.

## Licence, authorship and AI disclosure

Code and proofs: MIT (see `LICENSE`). Author and responsible maintainer:
Jeromie Beasley. AI systems contributed under the author's direction and are
not authors; the automation disclosure, including the Open Math/Ultramath
swarms (`smxrvlgzf` and the local packaging swarm) and model names, is recorded
in `formalization.yaml`. Submission goes to
<https://submit.palomar-registry.org/> after review and an exact public commit.
