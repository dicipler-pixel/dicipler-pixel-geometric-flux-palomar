module

public import GeometricFlux.Pauli.Core
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

import all Mathlib.Analysis.Complex.Basic
import all Mathlib.Basic.Real.Basic

/-!
# Spectral projections of involutions and the Pauli eigenline

For an involution `A` on a complex vector space, we identify the range and kernel
of `(1 - A) / 2` with the `-1` and `1` eigenspaces.  On an inner-product space,
this gives the unique symmetric projection onto the `-1` eigenspace.  We apply
this to the Pauli matrix of a unit vector in Euclidean three-space.
-/

open WithLp
open scoped ComplexConjugate

@[expose] public section

noncomputable section

namespace LinearMap

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The spectral projection onto the `-1` eigenspace of an involution. -/
def negSpectralProjection (A : Module.End ℂ E) : Module.End ℂ E :=
  (2 : ℂ)⁻¹ • (1 - A)

@[simp] theorem negSpectralProjection_apply (A : Module.End ℂ E) (x : E) :
    negSpectralProjection A x = (2 : ℂ)⁻¹ • (x - A x) := by
  simp [negSpectralProjection]

theorem negSpectralProjection_apply_eq_zero_iff (A : Module.End ℂ E) (x : E) :
    negSpectralProjection A x = 0 ↔ A x = x := by
  rw [negSpectralProjection_apply]
  constructor
  · intro h
    have hz : x - A x = 0 := (smul_eq_zero.mp h).resolve_left (by norm_num)
    exact (sub_eq_zero.mp hz).symm
  · intro h
    rw [h, sub_self, smul_zero]

theorem negSpectralProjection_apply_eq_self_iff (A : Module.End ℂ E) (x : E) :
    negSpectralProjection A x = x ↔ A x = -x := by
  rw [negSpectralProjection_apply]
  constructor
  · intro h
    have h' : x - A x = (2 : ℂ) • x := by
      calc
        x - A x = (2 : ℂ) • ((2 : ℂ)⁻¹ • (x - A x)) := by simp [smul_smul]
        _ = (2 : ℂ) • x := by rw [h]
    have h'' : x - A x = x + x := by simpa [two_smul] using h'
    calc
      A x = x - (x - A x) := by abel
      _ = x - (x + x) := by rw [h'']
      _ = -x := by abel
  · intro h
    rw [h]
    simp only [sub_neg_eq_add, ← two_smul ℂ x, smul_smul]
    norm_num

theorem isIdempotentElem_negSpectralProjection {A : Module.End ℂ E}
    (hA : A * A = 1) : IsIdempotentElem (negSpectralProjection A) := by
  have hA' (x : E) : A (A x) = x := by
    have h := congrArg (fun T : Module.End ℂ E => T x) hA
    simpa [mul_apply_eq_comp] using h
  rw [IsIdempotentElem]
  ext x
  simp only [mul_apply_eq_comp, negSpectralProjection_apply, map_smul, map_sub, hA']
  rw [← smul_sub]
  calc
    (2 : ℂ)⁻¹ • (2 : ℂ)⁻¹ • (x - A x - (A x - x)) =
        (2 : ℂ)⁻¹ • (x - A x) := by
      rw [show x - A x - (A x - x) = (2 : ℂ) • (x - A x) by module]
      simp [smul_smul]

theorem range_negSpectralProjection {A : Module.End ℂ E} (hA : A * A = 1) :
    (negSpectralProjection A).range = A.eigenspace (-1) := by
  ext x
  rw [LinearMap.IsIdempotentElem.mem_range_iff (isIdempotentElem_negSpectralProjection hA),
    Module.End.mem_eigenspace_iff, negSpectralProjection_apply_eq_self_iff]
  simp

theorem ker_negSpectralProjection (A : Module.End ℂ E) :
    (negSpectralProjection A).ker = A.eigenspace 1 := by
  ext x
  rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff,
    negSpectralProjection_apply_eq_zero_iff]
  simp

section InnerProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem isSymmetric_negSpectralProjection {A : Module.End ℂ H} (hA : A.IsSymmetric) :
    (negSpectralProjection A).IsSymmetric := by
  exact IsSymmetric.smul (c := (2 : ℂ)⁻¹)
    (by rw [map_inv₀, Complex.conj_ofNat]) (IsSymmetric.one.sub hA)

theorem isSymmetricProjection_negSpectralProjection {A : Module.End ℂ H}
    (hA : A * A = 1) (hsymm : A.IsSymmetric) :
    (negSpectralProjection A).IsSymmetricProjection where
  isIdempotentElem := isIdempotentElem_negSpectralProjection hA
  isSymmetric := isSymmetric_negSpectralProjection hsymm

/-- A symmetric idempotent with the `-1` eigenspace as its range is uniquely
`negSpectralProjection A`. -/
theorem eq_negSpectralProjection_of_isSymmetricProjection {A T : Module.End ℂ H}
    (hA : A * A = 1) (hsymm : A.IsSymmetric) (hT : T.IsSymmetricProjection)
    (h_range : T.range = A.eigenspace (-1)) : T = negSpectralProjection A := by
  exact hT.ext (isSymmetricProjection_negSpectralProjection hA hsymm)
    (h_range.trans (range_negSpectralProjection hA).symm)

end InnerProduct

end LinearMap

namespace GeometricFlux.Pauli.Spectral

/-- A real vector in Euclidean three-space. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- The complex two-dimensional spinor space with its Euclidean inner product. -/
abbrev Spinor := EuclideanSpace ℂ (Fin 2)

/-- The lower spectral projection, regarded as an operator on Euclidean spinor space. -/
def lowerProjectorLin (n : Vec3) : Module.End ℂ Spinor :=
  LinearMap.negSpectralProjection (sigma (ofLp n)).toEuclideanLin

theorem sum_sq_eq_one {n : Vec3} (hn : ‖n‖ = 1) :
    n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq n
  rw [hn] at h
  simpa [Fin.sum_univ_three] using h.symm

theorem sigma_isHermitian (n : Vec3) : (sigma (ofLp n)).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma, Matrix.conjTranspose, Complex.ext_iff]

@[simp] theorem sigma_trace (n : Vec3) : (sigma (ofLp n)).trace = 0 := by
  simp [sigma, Matrix.trace, Fin.sum_univ_two]

theorem sigma_det {n : Vec3} (hn : ‖n‖ = 1) : (sigma (ofLp n)).det = -1 := by
  have h := sum_sq_eq_one hn
  simp [sigma, Matrix.det_fin_two]
  apply Complex.ext <;> simp <;> nlinarith

theorem sigma_sq {n : Vec3} (hn : ‖n‖ = 1) : sigma (ofLp n) * sigma (ofLp n) = 1 := by
  have h := sum_sq_eq_one hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> constructor <;> nlinarith

/-- Matrix form of `lowerProjectorLin`: it is exactly `(I - n·σ) / 2`. -/
theorem lowerProjectorLin_eq (n : Vec3) :
    lowerProjectorLin n = ((2 : ℂ)⁻¹ • (1 - sigma (ofLp n))).toEuclideanLin := by
  simp [lowerProjectorLin, LinearMap.negSpectralProjection, Module.End.one_eq_id]

theorem sigma_toEuclideanLin_sq {n : Vec3} (hn : ‖n‖ = 1) :
    (sigma (ofLp n)).toEuclideanLin * (sigma (ofLp n)).toEuclideanLin = 1 := by
  change Matrix.toLpLinAlgEquiv 2 (sigma (ofLp n)) * Matrix.toLpLinAlgEquiv 2 (sigma (ofLp n)) = 1
  rw [← map_mul, sigma_sq hn, map_one]

theorem lowerProjectorLin_isIdempotentElem {n : Vec3} (hn : ‖n‖ = 1) :
    IsIdempotentElem (lowerProjectorLin n) :=
  LinearMap.isIdempotentElem_negSpectralProjection (sigma_toEuclideanLin_sq hn)

/-- The range of the lower Pauli projector is the full `-1` eigenspace. -/
theorem lowerProjectorLin_range {n : Vec3} (hn : ‖n‖ = 1) :
    (lowerProjectorLin n).range = Module.End.eigenspace (sigma (ofLp n)).toEuclideanLin (-1) :=
  LinearMap.range_negSpectralProjection (sigma_toEuclideanLin_sq hn)

/-- The kernel of the lower Pauli projector is the full `+1` eigenspace. -/
theorem lowerProjectorLin_ker (n : Vec3) :
    (lowerProjectorLin n).ker = Module.End.eigenspace (sigma (ofLp n)).toEuclideanLin 1 :=
  LinearMap.ker_negSpectralProjection _

theorem sigma_isSymmetric (n : Vec3) : (sigma (ofLp n)).toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (sigma_isHermitian n)

theorem lowerProjectorLin_isSymmetric (n : Vec3) : (lowerProjectorLin n).IsSymmetric :=
  LinearMap.isSymmetric_negSpectralProjection (sigma_isSymmetric n)

theorem lowerProjectorLin_isSymmetricProjection {n : Vec3} (hn : ‖n‖ = 1) :
    (lowerProjectorLin n).IsSymmetricProjection where
  isIdempotentElem := lowerProjectorLin_isIdempotentElem hn
  isSymmetric := lowerProjectorLin_isSymmetric n

/-- There is a unique symmetric projection with the lower Pauli eigenspace as range. -/
theorem eq_lowerProjectorLin_of_isSymmetricProjection {n : Vec3} (hn : ‖n‖ = 1)
    {T : Module.End ℂ Spinor} (hT : T.IsSymmetricProjection)
    (h_range : T.range = Module.End.eigenspace (sigma (ofLp n)).toEuclideanLin (-1)) :
    T = lowerProjectorLin n :=
  LinearMap.eq_negSpectralProjection_of_isSymmetricProjection
    (sigma_toEuclideanLin_sq hn) (sigma_isSymmetric n) hT h_range

theorem sigma_charpoly {n : Vec3} (hn : ‖n‖ = 1) :
    (sigma (ofLp n)).charpoly = Polynomial.X ^ 2 - 1 := by
  rw [Matrix.charpoly_fin_two, sigma_trace, sigma_det hn]
  simp [sub_eq_add_neg]

theorem sigma_toEuclideanLin_charpoly {n : Vec3} (hn : ‖n‖ = 1) :
    (sigma (ofLp n)).toEuclideanLin.charpoly = Polynomial.X ^ 2 - 1 := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin,
    sigma_charpoly hn]

/-- For a unit vector, the eigenvalues of `n·σ` are precisely `+1` and `-1`. -/
theorem sigma_hasEigenvalue_iff {n : Vec3} (hn : ‖n‖ = 1) (μ : ℂ) :
    Module.End.HasEigenvalue (sigma (ofLp n)).toEuclideanLin μ ↔ μ = 1 ∨ μ = -1 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, sigma_toEuclideanLin_charpoly hn]
  simp [Polynomial.IsRoot, sub_eq_zero, sq_eq_one_iff]

/-- The lower eigenspace is nonzero for every unit vector. -/
theorem sigma_eigenspace_neg_ne_bot {n : Vec3} (hn : ‖n‖ = 1) :
    Module.End.eigenspace (sigma (ofLp n)).toEuclideanLin (-1) ≠ ⊥ :=
  Module.End.hasEigenvalue_iff.mp ((sigma_hasEigenvalue_iff hn (-1)).mpr (Or.inr rfl))

/-- The upper eigenspace is nonzero for every unit vector. -/
theorem sigma_eigenspace_one_ne_bot {n : Vec3} (hn : ‖n‖ = 1) :
    Module.End.eigenspace (sigma (ofLp n)).toEuclideanLin 1 ≠ ⊥ :=
  Module.End.hasEigenvalue_iff.mp ((sigma_hasEigenvalue_iff hn 1).mpr (Or.inl rfl))

/-- The lower Pauli projector has a one-dimensional range. -/
theorem lowerProjectorLin_finrank_range {n : Vec3} (hn : ‖n‖ = 1) :
    Module.finrank ℂ (lowerProjectorLin n).range = 1 := by
  have hsum : Module.finrank ℂ (lowerProjectorLin n).range +
      Module.finrank ℂ (lowerProjectorLin n).ker = 2 := by
    simpa [Spinor] using (lowerProjectorLin n).finrank_range_add_finrank_ker
  have hr : (lowerProjectorLin n).range ≠ ⊥ := by
    rw [lowerProjectorLin_range hn]
    exact sigma_eigenspace_neg_ne_bot hn
  have hk : (lowerProjectorLin n).ker ≠ ⊥ := by
    rw [lowerProjectorLin_ker]
    exact sigma_eigenspace_one_ne_bot hn
  have hrpos : 0 < Module.finrank ℂ (lowerProjectorLin n).range :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hr)
  have hkpos : 0 < Module.finrank ℂ (lowerProjectorLin n).ker :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hk)
  omega

/-- The lower Pauli projector has a one-dimensional kernel. -/
theorem lowerProjectorLin_finrank_ker {n : Vec3} (hn : ‖n‖ = 1) :
    Module.finrank ℂ (lowerProjectorLin n).ker = 1 := by
  have hsum : Module.finrank ℂ (lowerProjectorLin n).range +
      Module.finrank ℂ (lowerProjectorLin n).ker = 2 := by
    simpa [Spinor] using (lowerProjectorLin n).finrank_range_add_finrank_ker
  rw [lowerProjectorLin_finrank_range hn] at hsum
  omega

/-- The `-1` eigenspace of a unit Pauli matrix is one-dimensional. -/
theorem sigma_finrank_eigenspace_neg {n : Vec3} (hn : ‖n‖ = 1) :
    Module.finrank ℂ (Module.End.eigenspace (sigma (ofLp n)).toEuclideanLin (-1)) = 1 := by
  rw [← lowerProjectorLin_range hn, lowerProjectorLin_finrank_range hn]

/-- The `+1` eigenspace of a unit Pauli matrix is one-dimensional. -/
theorem sigma_finrank_eigenspace_one {n : Vec3} (hn : ‖n‖ = 1) :
    Module.finrank ℂ (Module.End.eigenspace (sigma (ofLp n)).toEuclideanLin 1) = 1 := by
  rw [← lowerProjectorLin_ker, lowerProjectorLin_finrank_ker hn]

end GeometricFlux.Pauli.Spectral
