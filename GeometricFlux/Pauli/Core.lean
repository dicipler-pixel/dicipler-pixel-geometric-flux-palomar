module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

import all Mathlib.Analysis.Calculus.Deriv.Add
import all Mathlib.Analysis.Calculus.Deriv.Mul
import all Mathlib.Analysis.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Canonical Pauli matrices and lower-projector curvature

Raw coordinate vectors `Fin 3 → ℝ` are the single Pauli interface. Euclidean
vectors and operator-valued spectral projections are derived in separate modules.
-/

@[expose] public section

open Matrix
open scoped Matrix Complex

namespace GeometricFlux.Pauli

noncomputable section

/-- The Pauli representation of a real three-vector. -/
def sigma (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a 2 : ℂ), (a 0 : ℂ) - Complex.I * a 1;
    (a 0 : ℂ) + Complex.I * a 1, -(a 2 : ℂ)]

@[simp] theorem sigma_apply_zero_zero (n : Fin 3 → ℝ) :
    sigma n 0 0 = (n 2 : ℂ) := rfl

@[simp] theorem sigma_apply_zero_one (n : Fin 3 → ℝ) :
    sigma n 0 1 = (n 0 : ℂ) - Complex.I * (n 1 : ℂ) := rfl

@[simp] theorem sigma_apply_one_zero (n : Fin 3 → ℝ) :
    sigma n 1 0 = (n 0 : ℂ) + Complex.I * (n 1 : ℂ) := rfl

@[simp] theorem sigma_apply_one_one (n : Fin 3 → ℝ) :
    sigma n 1 1 = -(n 2 : ℂ) := rfl

/-- The lower eigenprojector `(I - n · σ) / 2`. -/
def lowerProjector (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (1 - sigma n)

/-- Directional derivative of `lowerProjector`, in the direction `a`. -/
def lowerProjectorDeriv (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(2 : ℂ)⁻¹ • sigma a

@[simp] theorem sigma_zero : sigma 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma]

theorem sigma_add (a b : Fin 3 → ℝ) : sigma (a + b) = sigma a + sigma b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma, Complex.ofReal_add] <;> ring

theorem sigma_smul (r : ℝ) (a : Fin 3 → ℝ) : sigma (r • a) = (r : ℂ) • sigma a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma, Complex.ofReal_mul] <;> ring

@[simp] theorem sigma_neg (a : Fin 3 → ℝ) : sigma (-a) = -sigma a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma] <;> ring

@[simp] theorem trace_sigma (a : Fin 3 → ℝ) : trace (sigma a) = 0 := by
  simp [sigma, trace, Fin.sum_univ_two]

/-- The fundamental Pauli multiplication identity. -/
theorem sigma_mul (a b : Fin 3 → ℝ) :
    sigma a * sigma b = ((a ⬝ᵥ b : ℝ) : ℂ) • 1 + Complex.I • sigma (a ⨯₃ b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma, cross_apply, vec3_dotProduct, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> ring

/-- The Pauli commutator is twice `i` times the cross-product representation. -/
theorem sigma_commutator (a b : Fin 3 → ℝ) :
    sigma a * sigma b - sigma b * sigma a = (2 * Complex.I) • sigma (a ⨯₃ b) := by
  rw [sigma_mul, sigma_mul, ← cross_anticomm, sigma_neg, dotProduct_comm b a]
  module

/-- The trace of a product of Pauli matrices is twice the dot product. -/
@[simp] theorem trace_sigma_mul (a b : Fin 3 → ℝ) :
    trace (sigma a * sigma b) = ((2 * (a ⬝ᵥ b) : ℝ) : ℂ) := by
  rw [sigma_mul, trace_add, trace_smul, trace_smul, trace_sigma, trace_one]
  simp
  ring

/-- A Pauli matrix is Hermitian. -/
theorem sigma_isHermitian (a : Fin 3 → ℝ) : (sigma a).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma, Matrix.conjTranspose, Complex.ext_iff]

/-- The square of a unit Pauli matrix is the identity. -/
theorem sigma_sq (a : Fin 3 → ℝ) (ha : a ⬝ᵥ a = 1) : sigma a * sigma a = 1 := by
  rw [sigma_mul, ha, cross_self, sigma_zero]
  simp

@[simp] theorem trace_lowerProjector (n : Fin 3 → ℝ) : trace (lowerProjector n) = 1 := by
  simp [lowerProjector]

/-- The lower Pauli projector is Hermitian for every real vector. -/
theorem lowerProjector_isHermitian (n : Fin 3 → ℝ) : (lowerProjector n).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerProjector, sigma, Matrix.conjTranspose, Complex.ext_iff]

/-- For a unit vector, `(I - n · σ) / 2` is idempotent. -/
theorem lowerProjector_mul_self (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    lowerProjector n * lowerProjector n = lowerProjector n := by
  simp only [lowerProjector, mul_sub, sub_mul, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, sigma_sq n hn]
  module

/-- A unit Pauli matrix has eigenvalue `-1` on its lower projector. -/
theorem sigma_mul_lowerProjector (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    sigma n * lowerProjector n = -lowerProjector n := by
  simp only [lowerProjector, Matrix.mul_smul, mul_sub, mul_one, sigma_sq n hn]
  module

/-- The lower projector is a right spectral projector for eigenvalue `-1` as well. -/
theorem lowerProjector_mul_sigma (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    lowerProjector n * sigma n = -lowerProjector n := by
  simp only [lowerProjector, Matrix.smul_mul, sub_mul, one_mul, sigma_sq n hn]
  module

/-- The lower projector is affine in its vector argument. -/
theorem lowerProjector_add (n a : Fin 3 → ℝ) :
    lowerProjector (n + a) = lowerProjector n + lowerProjectorDeriv a := by
  simp only [lowerProjector, lowerProjectorDeriv, sigma_add]
  module

/-- Exact affine variation of the lower projector along a line in vector space. -/
theorem lowerProjector_add_smul (n a : Fin 3 → ℝ) (r : ℝ) :
    lowerProjector (n + r • a) - lowerProjector n = (r : ℂ) • lowerProjectorDeriv a := by
  simp only [lowerProjector, lowerProjectorDeriv, sigma_add, sigma_smul]
  module

/-- Commutator of directional derivatives of the lower projector. -/
theorem lowerProjectorDeriv_commutator (a b : Fin 3 → ℝ) :
    lowerProjectorDeriv a * lowerProjectorDeriv b - lowerProjectorDeriv b * lowerProjectorDeriv a =
      (Complex.I / 2) • sigma (a ⨯₃ b) := by
  calc
    _ = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) •
        (sigma a * sigma b - sigma b * sigma a) := by
      simp only [lowerProjectorDeriv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
      module
    _ = _ := by
      rw [sigma_commutator, smul_smul]
      congr 1
      ring

/-- Pairing the lower projector with a Pauli matrix under the matrix trace. -/
@[simp] theorem trace_lowerProjector_mul_sigma (n c : Fin 3 → ℝ) :
    trace (lowerProjector n * sigma c) = -((n ⬝ᵥ c : ℝ) : ℂ) := by
  rw [lowerProjector, Matrix.smul_mul, trace_smul]
  rw [sub_mul, one_mul, trace_sub, trace_sigma, trace_sigma_mul]
  simp only [smul_eq_mul, zero_sub]
  push_cast
  ring

/-- The geometric-flux identity for arbitrary real vectors; no unit hypothesis is needed. -/
theorem curvature (n a b : Fin 3 → ℝ) :
    Complex.I * trace (lowerProjector n *
      (lowerProjectorDeriv a * lowerProjectorDeriv b - lowerProjectorDeriv b * lowerProjectorDeriv a)) =
        (((n ⬝ᵥ (a ⨯₃ b)) / 2 : ℝ) : ℂ) := by
  rw [lowerProjectorDeriv_commutator, Matrix.mul_smul, trace_smul,
    trace_lowerProjector_mul_sigma]
  apply Complex.ext <;> simp; ring

/-- The complementary projector has the opposite curvature. -/
theorem complementProjector_curvature (n a b : Fin 3 → ℝ) :
    Complex.I * trace ((1 - lowerProjector n) *
      (lowerProjectorDeriv a * lowerProjectorDeriv b - lowerProjectorDeriv b * lowerProjectorDeriv a)) =
        -(((n ⬝ᵥ (a ⨯₃ b)) / 2 : ℝ) : ℂ) := by
  have hcomm : trace
      (lowerProjectorDeriv a * lowerProjectorDeriv b - lowerProjectorDeriv b * lowerProjectorDeriv a) = 0 := by
    rw [trace_sub, Matrix.trace_mul_comm (lowerProjectorDeriv b) (lowerProjectorDeriv a), sub_self]
  rw [sub_mul, one_mul, trace_sub, mul_sub, hcomm, curvature]
  simp



/-- Differentiation of every Pauli-matrix entry along a differentiable path. -/
theorem hasDerivAt_sigma_apply {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (i j : Fin 2) :
    HasDerivAt (fun t => sigma (f t) i j) (sigma f' i j) x := by
  have h0 := (hasDerivAt_pi.1 hf 0).ofReal_comp
  have h1 := (hasDerivAt_pi.1 hf 1).ofReal_comp
  have h2 := (hasDerivAt_pi.1 hf 2).ofReal_comp
  fin_cases i <;> fin_cases j
  · simpa [sigma] using h2
  · simpa [sigma, Pi.sub_def] using h0.sub (h1.const_mul Complex.I)
  · simpa [sigma, Pi.add_def] using h0.add (h1.const_mul Complex.I)
  · simpa [sigma, Pi.neg_def] using h2.neg

/-- Entrywise differentiation of the lower projector along a differentiable path. -/
theorem hasDerivAt_lowerProjector_apply {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (i j : Fin 2) :
    HasDerivAt (fun t => lowerProjector (f t) i j) (lowerProjectorDeriv f' i j) x := by
  have h := ((hasDerivAt_const x ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)).sub
    (hasDerivAt_sigma_apply hf i j)).const_smul (2 : ℂ)⁻¹
  simpa [lowerProjector, lowerProjectorDeriv, Pi.sub_def, Pi.smul_def] using h

/-- The `deriv` form of `hasDerivAt_lowerProjector_apply`. -/
theorem deriv_lowerProjector_apply {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (i j : Fin 2) :
    deriv (fun t => lowerProjector (f t) i j) x = lowerProjectorDeriv f' i j :=
  (hasDerivAt_lowerProjector_apply hf i j).deriv
end


end GeometricFlux.Pauli
