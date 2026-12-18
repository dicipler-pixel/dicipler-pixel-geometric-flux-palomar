# GeometricFlux — Palomar submission package

Palomar Registry submission package for the Lean 4 formalization accompanying
the version 6 draft *From Geometric Flux to Magnetic Charge: A Checked Pauli
Curvature and an Explicit Physical Bridge*
([pinned v6 draft](https://github.com/dicipler-pixel/geometric-flux-magnetic-charge-lean/blob/3431cda3b0a7ccd694a4ca93d83252cfcd56cbeb/paper/Geometric_Flux_and_Magnetic_Charge_v6.pdf),
Jeromie Beasley, 23 November 2026) and the earlier version 4 Zenodo record
([10.5281/zenodo.23972187](https://doi.org/10.5281/zenodo.23972187),
5 November 2026).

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
- `scripts/check-palomar-policy.py` — project-specific local policy check for
  line-1 `module` headers, size and forbidden-token rules, and symlinks.

## Verification

Run from the repository root:

```sh
python3 scripts/check-palomar-policy.py
lake build
lake build GeometricFlux Solution --wfail
```

The default `lake build` includes `Challenge.lean` and therefore reports the
deliberate statement-only `sorry` warnings for its theorem and definition
holes. `lake build GeometricFlux Solution --wfail` must complete with exit 0
and no diagnostics. `#print axioms` on every declaration in `comparator.json`
reports only `propext`, `Classical.choice` and `Quot.sound`. The Palomar
Comparator was run locally against the Palomar harness during assembly; its
helper script is not shipped in this repository.

## Mathematical context

This package is a machine-checked reconstruction of classical two-level
Pauli/Berry geometry — connecting to Wu–Yang (1975) two-chart gauge data,
Berry (1984) two-level curvature, and Provost–Vallée (1980) projector
geometry — together with reusable Mathlib scalar-clutching and
differentiable-idempotent APIs. It is not a new Chern-class or
magnetic-charge theorem; the cited literature supplies context and does not by
itself guarantee Palomar's research-interest/notability criterion.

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

Code and proofs: MIT (see `LICENSE`). Human project author and responsible
maintainer: Jeromie Beasley. The v6 draft's byline also prints GPT (OpenAI)
and Claude (Anthropic) as AI systems; they are disclosed as automation and
are not responsible maintainers. The automation disclosure, including the
Open Math/Ultramath swarms (`smxrvlgzf` and the local packaging swarm) and
model names, is recorded in `formalization.yaml`. Submission goes to
<https://submit.palomar-registry.org/> after review and an exact public commit.
