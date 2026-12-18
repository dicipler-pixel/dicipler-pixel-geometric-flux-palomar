# Provenance and licence alignment

This package was assembled from the accepted Open Math OS Ultramath swarm
`smxrvlgzf` artifacts (Lean 4.35.0 checks) and curated by the local builder
swarm `smxs3fjag` against Lean v4.37.0 with Mathlib v4.37.0; independent
double-checks were performed by swarm `smxs3fv6t`.

The root `LICENSE` is the MIT licence of the source repository
`geometric-flux-magnetic-charge-lean` (Copyright (c) 2026 Jeromie Beasley) and
matches `project.license: MIT` in `formalization.yaml`. Two accepted source
files (`smxrvlgzf/m3/Pauli.lean` and `smxrvlgzf/m5/Idempotent.lean`) carried
Apache-2.0 headers naming `Open Math OS contributors`; those files were
authored by the same Open Math OS agent workflow under Jeromie Beasley's
direction. For this snapshot their descendant modules
(`GeometricFlux/Pauli/Core.lean` and `GeometricFlux/Idempotent.lean`) are
distributed under the repository's MIT licence, with the original Open Math OS
contribution acknowledged here. No third-party copyrighted source is included.

Curated changes from the accepted artifacts: line-1 `module`, `public import`,
`@[expose] public section`; deduplication of the Pauli/sigma, projector,
spherical chart, Berry connection, normalization predicate, exponential loop
and normalization-differentiability APIs; Lean 4.37 compatibility fixes
(`ContinuousSMul` instance in radial calculus, `continuous_subtypeVal`,
`mul_apply_eq_comp`, direct `Deriv.Mul` import for `Direction`); and addition
of the four lower-eigenline seam theorems in `Challenge.lean`/`Solution.lean`
(`sigma_mulVec_north`, `sigma_mulVec_south`, `north_normalized`,
`south_normalized`), whose proofs are in `Solution.lean` over the explicit chart
definitions. `Solution.lean` imports all of `Mathlib` first so that instance
synthesis matches `Challenge.lean` (which imports all of Mathlib): earlier the
elaborated type of the `deriv` matrix in
`spherical_curvature_from_derivatives` differed only in the chosen
`NormedCommRing ℂ` instance (hence the retained
`Mathlib.Analysis.CStarAlgebra.Classes` import), and `no_global_regular_gauge`
differed only in the `ContinuousSMul ℝ ℝ` instance inside `HasDerivAt`; either
mismatch made the Palomar Comparator reject the statement as a syntactic
mismatch.

The audit findings recorded in `formalization.yaml` under
`fidelity.divergences` follow the independent `smxrvlgzf/m2` audit and the
double-check reports of `smxs3fv6t` (v6 line 270 is in the discussion after
`thm:cut`; the "eigenline bundle" phrasing is stronger than the concrete
two-chart spinor functions).

## Layered structural upgrade provenance

Six additional verified modules were integrated into `GeometricFlux/` from the
Open Math OS Ultramath swarms `smxstd0pl`, `smxste0l2`, and audit swarm
`smxsu84si`, each refactored to start with `module` on line 1, use
`public import` and `@[expose] public section`, and remove `import Solution`:

- `GeometricFlux/CurvatureWinding.lean` — from `smxste0l2/m1/AllDegreeCorrespondence.lean`
  (single source of truth for degree-`n` azimuthal pullback definitions and the
  structural two-cap FTC correspondence; `CurvatureWindingDegreeN.lean` was dropped).
- `GeometricFlux/CylinderStokes.lean` — from `smxstd0pl/m1/CylinderStokes.lean`
  (general two-hemisphere rectangle Stokes identity and Pauli specialization).
- `GeometricFlux/GaugeWinding.lean` — from `smxstd0pl/m2/candidate/GaugeWinding.lean`
  (general Hilbert-space gauge-lift winding theorem; computed final corollaries
  were dropped or reproved through `CylinderStokes`).
- `GeometricFlux/CurvatureWindingCartan.lean` — from `smxste0l2/m10/CurvatureWindingCartan.lean`
  (coordinate Cartan `dA = F` identity and general two-parameter Berry Cartan formula).
- `GeometricFlux/BlochArea.lean` — from `smxstd0pl/m7/BlochArea.lean`
  (chart-free Bloch-sphere area magnitude and linear-dependence nondegeneracy).
- `GeometricFlux/CurvatureWindingAudit.lean` — from `smxstd0pl/m5/candidate/CurvatureWindingAudit.lean`
  (unselected supporting module documenting sharpness limits and countermodels).

Redundant evaluation and smoke-check scripts (`CurvatureWindingDegreeN.lean`,
`PauliDegreeChecks.lean`, `PauliSectionCheck.lean`, `PauliSignCheck.lean`,
`SignCheck.lean`) were intentionally excluded. Root `LICENSE` (MIT) is unchanged.

## Section 7 folded theorems

Section 7 of `Challenge.lean`/`Solution.lean` restores seven results that v6
presents as checked (v6 Section 4 'Pole obstruction' and 'Latitude-cut
independence', Section 5 'Derived band-flux cancellation'):
`no_global_regular_gauge`, `flux_is_transition_jump`, `flux_one_at_every_cut`,
`spherical_curvature_complement_from_derivatives`,
`sphericalFlux_complementCurvatureDensity`,
`normalizedFlux_complementCurvatureDensity` and `total_chern_zero`, together
with the definitions `northCoefficient`, `southCoefficient` and
`complementCurvatureDensity`. They were added to the statement surface and the
library proof file in the local Open Math OS session edits of 2026-12-18
(F11/F12 union); their proofs use the package's `GeometricFlux` API and
Mathlib only and are listed in `comparator.json` and `formalization.yaml` like
the other compared theorems.

## Coordinate-free intrinsic QGT provenance

`GeometricFlux/QuantumGeometricTensor.lean` is adapted from Jeromie Beasley's
`iqgt-core-lean` (commit `6160eb4`, dual-licensed MIT OR Apache-2.0). The
adapted module is taken strictly under the MIT licence option and carries no
Apache-2.0 header; upstream legacy Apache-headed Lean files are explicitly
covered by that dual licence.
corresponding to IQGT v7.3.1 (Zenodo record `23351266`, Section 6 Theorem 6.1 /
Corollary 6.2 eq. 6.1 and Appendix B-C) and UPG v3.2 (Zenodo record `23002919`,
Section 6.2 Theorem 6.1 eq. 14). It contains the coordinate-free QGT bound,
rigidity, unitary invariance, the rank-1 `ℂ²` saturation proof, its spherical
Pauli specialization, and the analytic `d = 3` strict positivity witness.
Section 8 of `Challenge.lean`/`Solution.lean` compares the five headline
theorems. This module came from the same Option B v2 assembly that supplied the
six layered modules above.
