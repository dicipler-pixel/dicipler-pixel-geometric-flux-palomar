module

/-
Copyright (c) 2026 Open Math OS contributors.
Released under MIT license as described in the file LICENSE.
Authors: Open Math OS contributors
-/

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section
/-!
# Infinitesimal calculus of idempotents

If `P` is a differentiable path consisting of idempotents, differentiating `P² = P`
gives `P' * P + P * P' = P'`.  This file develops the consequences of that equation in
an arbitrary normed ring.  In particular, both diagonal blocks `P * P' * P` and
`(1 - P) * P' * (1 - P)` vanish.  Matrices also have traceless derivatives.

The algebra is independent of matrix size, ground field, and orthogonality: only
idempotence, rather than being a star projection, is required.  The matrix analytic
results use `Matrix.Norms.Operator`, one of Mathlib's scoped normed-ring structures.
They apply in particular to real-parameter paths of finite complex matrices.

## Main declarations

* `IsIdempotentElem.Tangent`: the infinitesimal idempotence relation `D * P + P * D = D`.
* `IsIdempotentElem.sandwich_eq_zero` and `one_sub_sandwich_eq_zero`.
* `HasDerivAt.isIdempotentTangent`, including a local (eventually idempotent) hypothesis.
* `DifferentiableAt.deriv_isIdempotentTangent` and its sandwich corollaries.
* `IsIdempotentElem.Tangent.trace_eq_zero`.
* `HasDerivAt.trace`, `HasDerivAt.matrix_apply`, and `Matrix.deriv_eq_entrywise`.
* `DifferentiableAt.deriv_trace_eq_zero`: the derivative of the trace of a path of
  idempotents vanishes.

No curvature normalization, rank-one hypothesis, or Pauli-matrix computation is needed.
-/

noncomputable section

open Filter Matrix
open scoped Topology

namespace IsIdempotentElem

variable {A : Type*}

/-- `Tangent P D` is the infinitesimal form of idempotence: `D * P + P * D = D`.
This definition does not itself assume that `P` is idempotent. -/
def Tangent [Mul A] [Add A] (P D : A) : Prop :=
  D * P + P * D = D

namespace Tangent

variable [Ring A] {P D : A}

/-- Unfold the infinitesimal idempotence relation. -/
theorem eq (h : Tangent P D) : D * P + P * D = D := h

/-- The left off-diagonal form of the tangent relation. -/
theorem mul_left (h : Tangent P D) : P * D = D * (1 - P) := by
  calc
    P * D = (D * P + P * D) - D * P := by abel
    _ = D - D * P := by rw [h.eq]
    _ = D * (1 - P) := by rw [mul_sub, mul_one]

/-- The right off-diagonal form of the tangent relation. -/
theorem mul_right (h : Tangent P D) : D * P = (1 - P) * D := by
  calc
    D * P = (D * P + P * D) - P * D := by abel
    _ = D - P * D := by rw [h.eq]
    _ = (1 - P) * D := by rw [sub_mul, one_mul]

end Tangent

variable [Ring A] {P D : A}

/-- The diagonal `P`-block of a tangent vector vanishes. -/
theorem sandwich_eq_zero (hP : IsIdempotentElem P) (h : Tangent P D) :
    P * D * P = 0 := by
  calc
    P * D * P = D * (1 - P) * P := by rw [h.mul_left]
    _ = D * ((1 - P) * P) := by rw [mul_assoc]
    _ = 0 := by rw [hP.one_sub_mul_self, mul_zero]

/-- The diagonal `(1 - P)`-block of a tangent vector vanishes. -/
theorem one_sub_sandwich_eq_zero (hP : IsIdempotentElem P) (h : Tangent P D) :
    (1 - P) * D * (1 - P) = 0 := by
  calc
    (1 - P) * D * (1 - P) = D * P * (1 - P) := by rw [h.mul_right]
    _ = D * (P * (1 - P)) := by rw [mul_assoc]
    _ = 0 := by rw [hP.mul_one_sub_self, mul_zero]

end IsIdempotentElem

section NormedRing

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  {P : 𝕜 → A} {P' : A} {x : 𝕜}

/-- Differentiate `P² = P` locally, with the product taken in a noncommutative normed ring. -/
theorem HasDerivAt.isIdempotentTangent (hP : HasDerivAt P P' x)
    (hId : ∀ᶠ y in 𝓝 x, IsIdempotentElem (P y)) :
    IsIdempotentElem.Tangent (P x) P' := by
  have h := hP.mul hP
  change HasDerivAt (fun y => P y * P y) (P' * P x + P x * P') x at h
  have he : (fun y => P y * P y) =ᶠ[𝓝 x] P := hId.mono fun _ hy => hy.eq
  exact (h.congr_of_eventuallyEq he.symm).unique hP

/-- The derivative of a globally idempotent path has vanishing `P`-diagonal block. -/
theorem HasDerivAt.sandwich_eq_zero (hP : HasDerivAt P P' x)
    (hId : ∀ y, IsIdempotentElem (P y)) : P x * P' * P x = 0 :=
  (hId x).sandwich_eq_zero
    (hP.isIdempotentTangent (Filter.Eventually.of_forall hId))

/-- The derivative of a globally idempotent path has vanishing complementary block. -/
theorem HasDerivAt.one_sub_sandwich_eq_zero (hP : HasDerivAt P P' x)
    (hId : ∀ y, IsIdempotentElem (P y)) : (1 - P x) * P' * (1 - P x) = 0 :=
  (hId x).one_sub_sandwich_eq_zero
    (hP.isIdempotentTangent (Filter.Eventually.of_forall hId))

/-- `deriv` satisfies the infinitesimal idempotence relation locally. -/
theorem DifferentiableAt.deriv_isIdempotentTangent (hP : DifferentiableAt 𝕜 P x)
    (hId : ∀ᶠ y in 𝓝 x, IsIdempotentElem (P y)) :
    IsIdempotentElem.Tangent (P x) (deriv P x) :=
  hP.hasDerivAt.isIdempotentTangent hId

/-- `deriv` of an idempotent path has vanishing `P`-diagonal block. -/
theorem DifferentiableAt.deriv_sandwich_eq_zero (hP : DifferentiableAt 𝕜 P x)
    (hId : ∀ y, IsIdempotentElem (P y)) : P x * deriv P x * P x = 0 :=
  hP.hasDerivAt.sandwich_eq_zero hId

/-- `deriv` of an idempotent path has vanishing complementary diagonal block. -/
theorem DifferentiableAt.deriv_one_sub_sandwich_eq_zero (hP : DifferentiableAt 𝕜 P x)
    (hId : ∀ y, IsIdempotentElem (P y)) :
    (1 - P x) * deriv P x * (1 - P x) = 0 :=
  hP.hasDerivAt.one_sub_sandwich_eq_zero hId

end NormedRing

section MatrixAlgebra

namespace IsIdempotentElem.Tangent

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {P D : Matrix n n R}

/-- A tangent vector to an idempotent matrix has trace zero. -/
theorem trace_eq_zero (hP : IsIdempotentElem P) (h : Tangent P D) : Matrix.trace D = 0 := by
  have hz : Matrix.trace (D * P) = 0 := by
    calc
      Matrix.trace (D * P) = Matrix.trace (D * P * P) :=
        congrArg Matrix.trace (hP.mul_mul_self D).symm
      _ = Matrix.trace ((1 - P) * D * P) :=
        congrArg (fun B : Matrix n n R => Matrix.trace (B * P)) h.mul_right
      _ = Matrix.trace (P * (1 - P) * D) := Matrix.trace_mul_cycle _ _ _
      _ = 0 := by rw [hP.mul_one_sub_self, zero_mul, Matrix.trace_zero]
  rw [← h.eq, Matrix.trace_add, Matrix.trace_mul_comm P D, hz, add_zero]

end IsIdempotentElem.Tangent

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The trace of a matrix commutator is zero. -/
theorem trace_commutator_eq_zero (D E : Matrix n n R) :
    Matrix.trace (D * E - E * D) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Replacing `P` by `1 - P` reverses the sign of `Tr (P [D,E])`.
Neither idempotence nor a tangent hypothesis is needed for this algebraic identity. -/
theorem trace_one_sub_mul_commutator (P D E : Matrix n n R) :
    Matrix.trace ((1 - P) * (D * E - E * D)) =
      -Matrix.trace (P * (D * E - E * D)) := by
  rw [sub_mul, one_mul, Matrix.trace_sub, trace_commutator_eq_zero, zero_sub]

omit [DecidableEq n] in
/-- The projector-weighted trace of a commutator is alternating in its two tangent vectors. -/
theorem trace_mul_commutator_swap (P D E : Matrix n n R) :
    Matrix.trace (P * (E * D - D * E)) = -Matrix.trace (P * (D * E - E * D)) := by
  rw [show E * D - D * E = -(D * E - E * D) by abel, mul_neg, Matrix.trace_neg]

end Matrix

end MatrixAlgebra

section MatrixAnalysis

open scoped Matrix.Norms.Operator

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedCommRing R] [NormedAlgebra 𝕜 R] [FiniteDimensional 𝕜 R]

section Entry

variable {n : Type*} [Fintype n] {P : 𝕜 → Matrix n n R} {P' : Matrix n n R} {x : 𝕜}

/-- Matrix-entry evaluation commutes with `HasDerivAt`.
The proof uses continuity of entry evaluation in the operator norm, rather than entrywise
multiplication or a different norm structure. -/
theorem HasDerivAt.matrix_apply (hP : HasDerivAt P P' x) (i j : n) :
    HasDerivAt (fun y => P y i j) (P' i j) x := by
  let Lrow : Matrix n n R →ₗ[𝕜] (n → R) := LinearMap.proj i
  let Lentry : (n → R) →ₗ[𝕜] R := LinearMap.proj j
  let L₀ : Matrix n n R →ₗ[𝕜] R := Lentry.comp Lrow
  let L : Matrix n n R →L[𝕜] R := LinearMap.toContinuousLinearMap L₀
  convert L.hasFDerivAt.comp_hasDerivAt x hP using 1 <;> rfl

/-- Entrywise derivatives agree with the derivative of a matrix-valued function. -/
theorem Matrix.deriv_apply {P : 𝕜 → Matrix n n R} {x : 𝕜}
    (hP : DifferentiableAt 𝕜 P x) (i j : n) :
    deriv P x i j = deriv (fun y => P y i j) x := by
  have h := hP.hasDerivAt.matrix_apply i j
  exact h.unique h.differentiableAt.hasDerivAt

/-- The matrix derivative is exactly the matrix of derivatives of its entries. -/
theorem Matrix.deriv_eq_entrywise {P : 𝕜 → Matrix n n R} {x : 𝕜}
    (hP : DifferentiableAt 𝕜 P x) :
    deriv P x = fun i j => deriv (fun y => P y i j) x := by
  ext i j
  exact Matrix.deriv_apply hP i j

end Entry

section Trace

variable {n : Type*} [Fintype n] [DecidableEq n]
  {P : 𝕜 → Matrix n n R} {P' : Matrix n n R} {x : 𝕜}

omit [DecidableEq n] in
/-- Trace commutes with `HasDerivAt` for finite matrices over a normed ring. -/
theorem HasDerivAt.trace (hP : HasDerivAt P P' x) :
    HasDerivAt (fun y => Matrix.trace (P y)) (Matrix.trace P') x := by
  let L : Matrix n n R →L[𝕜] R :=
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n 𝕜 R)
  convert L.hasFDerivAt.comp_hasDerivAt x hP using 1 <;> rfl

omit [DecidableEq n] in
/-- Trace commutes with `deriv` for a differentiable matrix-valued function. -/
theorem DifferentiableAt.deriv_trace {P : 𝕜 → Matrix n n R} {x : 𝕜}
    (hP : DifferentiableAt 𝕜 P x) :
    deriv (fun y => Matrix.trace (P y)) x = Matrix.trace (deriv P x) :=
  hP.hasDerivAt.trace.deriv

end Trace

section Commutative

variable {n : Type*} [Fintype n] [DecidableEq n]
  {P : 𝕜 → Matrix n n R} {x : 𝕜}

/-- The trace of a differentiable path of idempotent matrices has derivative zero. -/
theorem DifferentiableAt.deriv_trace_eq_zero (hP : DifferentiableAt 𝕜 P x)
    (hId : ∀ y, IsIdempotentElem (P y)) :
    deriv (fun y => Matrix.trace (P y)) x = 0 := by
  rw [hP.deriv_trace]
  exact IsIdempotentElem.Tangent.trace_eq_zero (hId x)
    (hP.deriv_isIdempotentTangent (Filter.Eventually.of_forall hId))

/-- The entrywise derivative of a path of idempotents satisfies the same tangent relation
as the matrix derivative, with no entrywise product calculation. -/
theorem Matrix.entrywiseDeriv_isIdempotentTangent (hP : DifferentiableAt 𝕜 P x)
    (hId : ∀ y, IsIdempotentElem (P y)) :
    IsIdempotentElem.Tangent (P x) (fun i j => deriv (fun y => P y i j) x) := by
  rw [← Matrix.deriv_eq_entrywise hP]
  exact hP.deriv_isIdempotentTangent (Filter.Eventually.of_forall hId)

end Commutative

end MatrixAnalysis
