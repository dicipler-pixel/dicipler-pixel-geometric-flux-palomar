module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Data.Matrix.Basic
public import GeometricFlux.Pauli.Core
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# The Pauli representation of the three-dimensional Clifford algebra

This file constructs the real algebra homomorphism from the Clifford algebra of
`Fin 3 → ℝ`, equipped with its standard positive quadratic form, to complex
`2 × 2` matrices.  The three standard basis vectors are mapped to the Pauli
matrices.  We also prove that this representation is surjective, by giving an
explicit preimage in the eight-dimensional real sigma algebra.
-/

@[expose] public section

namespace GeometricFlux.Pauli

noncomputable section

open Matrix

/-- Real coordinate three-space. -/
abbrev Vec := Fin 3 → ℝ

/-- Complex two-by-two matrices, regarded as a real algebra. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- The standard positive quadratic form on coordinate three-space. -/
def quadraticForm : QuadraticForm ℝ Vec :=
  QuadraticMap.weightedSumSquares ℝ (fun _ ↦ (1 : ℝ))

@[simp] theorem quadraticForm_apply (v : Vec) :
    quadraticForm v = ∑ i, v i * v i := by
  simp [quadraticForm]

/-- `v ↦ v · σ` as a real-linear map. -/
noncomputable def sigmaLinearMap : Vec →ₗ[ℝ] Mat where
  toFun := sigma
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigma] <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigma] <;> ring

@[simp] theorem sigmaLinearMap_apply (v : Vec) : sigmaLinearMap v = sigma v := rfl

/-- The Pauli square relation `(v · σ)² = |v|² I`. -/
theorem sigma_sq_quadratic (v : Vec) :
    sigma v * sigma v = algebraMap ℝ Mat (quadraticForm v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma, quadraticForm, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      QuadraticMap.weightedSumSquares_apply, algebraMap_matrix_apply] <;>
    apply Complex.ext <;> simp <;> ring

/-- The Pauli representation, obtained from the Clifford universal property. -/
noncomputable def cliffordMap : CliffordAlgebra quadraticForm →ₐ[ℝ] Mat :=
  CliffordAlgebra.lift quadraticForm ⟨sigmaLinearMap, sigma_sq_quadratic⟩

@[simp] theorem cliffordMap_ι (v : Vec) :
    cliffordMap (CliffordAlgebra.ι quadraticForm v) = sigma v := by
  simp [cliffordMap, sigmaLinearMap]

/-- Polarization of the standard quadratic form is twice the dot product. -/
theorem quadraticForm_polar (v w : Vec) :
    QuadraticMap.polar quadraticForm v w = 2 * ∑ i, v i * w i := by
  simp only [QuadraticMap.polar, quadraticForm, Pi.add_apply,
    QuadraticMap.weightedSumSquares_apply, one_smul]
  rw [Finset.mul_sum]
  simp_rw [show ∀ i, 2 * (v i * w i) = (v i + w i) * (v i + w i) -
    v i * v i - w i * w i from fun i ↦ by ring]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]

/-- The anticommutator is obtained by mapping the Clifford polar identity. -/
theorem sigma_mul_add_swap (v w : Vec) :
    sigma v * sigma w + sigma w * sigma v =
      algebraMap ℝ Mat (2 * ∑ i, v i * w i) := by
  calc
    sigma v * sigma w + sigma w * sigma v =
        cliffordMap (CliffordAlgebra.ι quadraticForm v * CliffordAlgebra.ι quadraticForm w +
          CliffordAlgebra.ι quadraticForm w * CliffordAlgebra.ι quadraticForm v) := by
      simp only [map_add, map_mul, cliffordMap_ι]
    _ = cliffordMap (algebraMap ℝ _ (QuadraticMap.polar quadraticForm v w)) := by
      rw [CliffordAlgebra.ι_mul_ι_add_swap]
    _ = algebraMap ℝ Mat (QuadraticMap.polar quadraticForm v w) := cliffordMap.commutes _
    _ = algebraMap ℝ Mat (2 * ∑ i, v i * w i) := by rw [quadraticForm_polar]

/-- The standard coordinate basis vectors. -/
def basisVector (i : Fin 3) : Vec := Pi.single i 1

/-- The three Pauli matrices, uniformly indexed. -/
def generator (i : Fin 3) : Mat := sigma (basisVector i)

/-- The three generators in the Clifford algebra. -/
def cliffordGenerator (i : Fin 3) : CliffordAlgebra quadraticForm :=
  CliffordAlgebra.ι quadraticForm (basisVector i)

@[simp] theorem cliffordMap_cliffordGenerator (i : Fin 3) :
    cliffordMap (cliffordGenerator i) = generator i := by
  simp [cliffordGenerator, generator]

@[simp] theorem generator_zero : generator 0 = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [generator, basisVector, sigma]

@[simp] theorem generator_one : generator 1 = !![0, -Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [generator, basisVector, sigma]

@[simp] theorem generator_two : generator 2 = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [generator, basisVector, sigma]

/-- An explicit Clifford preimage of a complex two-by-two sigma.

The eight coefficients are respectively those of `1`, `I`, `σ₁`, `σ₂`,
`σ₃`, `Iσ₁`, `Iσ₂`, and `Iσ₃`.
-/
def preimage (A : Mat) : CliffordAlgebra quadraticForm :=
  (((A 0 0).re + (A 1 1).re) / 2 : ℝ) • 1 +
  (((A 0 0).im + (A 1 1).im) / 2 : ℝ) •
    (cliffordGenerator 0 * cliffordGenerator 1 * cliffordGenerator 2) +
  (((A 0 1).re + (A 1 0).re) / 2 : ℝ) • cliffordGenerator 0 +
  (((A 1 0).im - (A 0 1).im) / 2 : ℝ) • cliffordGenerator 1 +
  (((A 0 0).re - (A 1 1).re) / 2 : ℝ) • cliffordGenerator 2 +
  (((A 0 1).im + (A 1 0).im) / 2 : ℝ) •
    (cliffordGenerator 1 * cliffordGenerator 2) +
  (((A 0 1).re - (A 1 0).re) / 2 : ℝ) •
    (cliffordGenerator 2 * cliffordGenerator 0) +
  (((A 0 0).im - (A 1 1).im) / 2 : ℝ) •
    (cliffordGenerator 0 * cliffordGenerator 1)

@[simp] theorem cliffordMap_preimage (A : Mat) : cliffordMap (preimage A) = A := by
  simp only [preimage, map_add, map_mul, map_smul, map_one,
    cliffordMap_cliffordGenerator, generator_zero, generator_one, generator_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;>
    apply Complex.ext <;> simp <;> ring

/-- The three Pauli matrices generate the full real algebra of complex `2 × 2` matrices. -/
theorem cliffordMap_surjective : Function.Surjective cliffordMap := by
  intro A
  exact ⟨preimage A, cliffordMap_preimage A⟩

@[simp] theorem cliffordMap_range : cliffordMap.range = ⊤ := by
  exact (AlgHom.range_eq_top cliffordMap).mpr cliffordMap_surjective

end
end GeometricFlux.Pauli
