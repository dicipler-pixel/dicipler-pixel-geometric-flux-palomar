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
