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
definitions. `Solution.lean` also imports `Mathlib.Analysis.CStarAlgebra.Classes`
so that `NormedCommRing ℂ` instance synthesis matches `Challenge.lean` (which
imports all of Mathlib); without it the elaborated type of the `deriv` matrix in
`spherical_curvature_from_derivatives` differed only in the chosen instance and
the Palomar Comparator rejected the statement as a syntactic mismatch.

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

## Coordinate-free intrinsic QGT provenance

- `GeometricFlux/QuantumGeometricTensor.lean` — adapted from Jeromie Beasley's
  `iqgt-core-lean` (commit `6160eb4`, dual-licensed MIT OR Apache-2.0; taken
  strictly under the **MIT** licence option, with zero Apache-2.0 headers),
  corresponding to IQGT v7.3.1 (Zenodo record `23351266`, §6 Thm 6.1 / Cor 6.2
  eq. 6.1 and App. B–C) and UPG v3.2 (Zenodo record `23002919`, §6.2 Thm 6.1
  eq. 14). Extended with a coordinate-free rank-1 `ℂ²` saturation proof
  (`qgt_rankOne_fin2_saturation`), its specialization to the spherical Pauli
  projector (`pauli_spherical_qgt_saturation`), and an analytic `d = 3` strict
  positivity witness (`qgt_strict_pos_dim_three`) upgrading IQGT App. C to a
  formal Lean proof.
