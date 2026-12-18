module

public import GeometricFlux.Idempotent

/-! Instantiation tests for `GeometricFlux.Idempotent`, using a nonconstant affine idempotent path. -/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

/-- A nonconstant affine path of real upper-triangular idempotents. -/
def unipotentProjector (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, t; 0, 0]

theorem unipotentProjector_isIdempotent (t : ℝ) :
    IsIdempotentElem (unipotentProjector t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipotentProjector, Matrix.mul_apply, Fin.sum_univ_two]

theorem unipotentProjector_differentiable (x : ℝ) :
    DifferentiableAt ℝ unipotentProjector x := by
  apply differentiableAt_pi.mpr
  intro i
  apply differentiableAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [unipotentProjector]

/-- The derivative computed at the matrix level is the expected off-diagonal matrix. -/
theorem deriv_unipotentProjector (x : ℝ) :
    deriv unipotentProjector x = !![0, 1; 0, 0] := by
  rw [Matrix.deriv_eq_entrywise (unipotentProjector_differentiable x)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentProjector]

/-- The generic sandwich theorem applies to this path; this is not a constant-projector example. -/
example (x : ℝ) :
    unipotentProjector x * deriv unipotentProjector x * unipotentProjector x = 0 :=
  (unipotentProjector_differentiable x).deriv_sandwich_eq_zero
    unipotentProjector_isIdempotent

/-- The complementary diagonal block also vanishes. -/
example (x : ℝ) :
    (1 - unipotentProjector x) * deriv unipotentProjector x *
      (1 - unipotentProjector x) = 0 :=
  (unipotentProjector_differentiable x).deriv_one_sub_sandwich_eq_zero
    unipotentProjector_isIdempotent

/-- The abstract trace theorem specializes to a real matrix over the real parameter field. -/
example (x : ℝ) :
    deriv (fun y => Matrix.trace (unipotentProjector y)) x = 0 :=
  (unipotentProjector_differentiable x).deriv_trace_eq_zero
    unipotentProjector_isIdempotent

/-- The same API specializes to real-parameter paths of complex matrices, as used by Pauli
projectors; no new instances or entrywise norm setup are required. -/
example {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ}
    (hP : DifferentiableAt ℝ P x) (hId : ∀ y, IsIdempotentElem (P y)) :
    IsIdempotentElem.Tangent (P x) (fun i j => deriv (fun y => P y i j) x) :=
  Matrix.entrywiseDeriv_isIdempotentTangent hP hId
