module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# The spherical orthonormal frame in three dimensions

This file isolates the real geometry used by the geometric-flux calculation.
We use `EuclideanSpace ℝ (Fin 3)` throughout, and lift Mathlib's existing
`crossProduct` on `Fin 3 → ℝ` through `WithLp.toLp`.

No differentiability or integration is needed for the algebraic identities in
this file. In particular, the tangent vectors below are defined by their
formulas; their identification with derivatives belongs in a calculus module.
-/

open Matrix WithLp

open scoped Matrix InnerProductSpace

@[expose] public section

namespace GeometricFlux.SphericalGeometry

noncomputable section

/-- Real Euclidean three-space, with its `L²` norm and inner product. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- The cross product on Euclidean three-space.

This is a thin `WithLp` wrapper around Mathlib's `crossProduct`; the wrapper
keeps the Euclidean norm and inner product on the resulting vector. -/
def cross (v w : Vec3) : Vec3 := toLp 2 (ofLp v ⨯₃ ofLp w)

@[simp]
theorem ofLp_cross (v w : Vec3) : ofLp (cross v w) = ofLp v ⨯₃ ofLp w := rfl

/-- The Euclidean inner product is the coordinate dot product. -/
theorem inner_eq_dotProduct (v w : Vec3) : ⟪v, w⟫_ℝ = ofLp v ⬝ᵥ ofLp w := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

@[simp]
theorem inner_self_cross (v w : Vec3) : ⟪v, cross v w⟫_ℝ = 0 := by
  simp [inner_eq_dotProduct]

@[simp]
theorem inner_cross_self (v w : Vec3) : ⟪w, cross v w⟫_ℝ = 0 := by
  simp [inner_eq_dotProduct]

/-- The unit radial vector with polar angle `θ` and azimuthal angle `φ`. -/
def spherical (θ φ : ℝ) : Vec3 :=
  !₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- The polar tangent vector. -/
def polarTangent (θ φ : ℝ) : Vec3 :=
  !₂[Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

/-- The azimuthal tangent vector, including its scale factor `sin θ`. -/
def azimuthalTangent (θ φ : ℝ) : Vec3 :=
  !₂[-Real.sin θ * Real.sin φ, Real.sin θ * Real.cos φ, 0]

/-- The unit vector in the direction of increasing azimuth. -/
def azimuthalDirection (φ : ℝ) : Vec3 := !₂[-Real.sin φ, Real.cos φ, 0]

/-- The north pole. -/
def northPole : Vec3 := !₂[0, 0, 1]

/-- The south pole. -/
def southPole : Vec3 := !₂[0, 0, -1]

private theorem norm_of_norm_sq_eq_one {v : Vec3} (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp
  simpa using h

@[simp]
theorem spherical_norm_sq (θ φ : ℝ) : ‖spherical θ φ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [spherical, PiLp.toLp_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]

@[simp]
theorem norm_spherical (θ φ : ℝ) : ‖spherical θ φ‖ = 1 :=
  norm_of_norm_sq_eq_one (spherical_norm_sq θ φ)

theorem spherical_mem_unitSphere (θ φ : ℝ) :
    spherical θ φ ∈ Metric.sphere (0 : Vec3) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_spherical θ φ)

theorem spherical_ne_zero (θ φ : ℝ) : spherical θ φ ≠ 0 := by
  intro h
  have hn := norm_spherical θ φ
  rw [h, norm_zero] at hn
  norm_num at hn

@[simp]
theorem polarTangent_norm_sq (θ φ : ℝ) : ‖polarTangent θ φ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [polarTangent, PiLp.toLp_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]

@[simp]
theorem norm_polarTangent (θ φ : ℝ) : ‖polarTangent θ φ‖ = 1 :=
  norm_of_norm_sq_eq_one (polarTangent_norm_sq θ φ)

@[simp]
theorem norm_azimuthalDirection (φ : ℝ) : ‖azimuthalDirection φ‖ = 1 := by
  apply norm_of_norm_sq_eq_one
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [azimuthalDirection, Fin.sum_univ_three, Real.sin_sq_add_cos_sq]

@[simp]
theorem azimuthalTangent_norm_sq (θ φ : ℝ) :
    ‖azimuthalTangent θ φ‖ ^ 2 = Real.sin θ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [azimuthalTangent, PiLp.toLp_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  nlinarith [Real.sin_sq_add_cos_sq φ]

@[simp]
theorem norm_azimuthalTangent (θ φ : ℝ) : ‖azimuthalTangent θ φ‖ = |Real.sin θ| := by
  calc
    ‖azimuthalTangent θ φ‖ = Real.sqrt (‖azimuthalTangent θ φ‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (Real.sin θ ^ 2) := by rw [azimuthalTangent_norm_sq]
    _ = |Real.sin θ| := Real.sqrt_sq_eq_abs _

@[simp]
theorem spherical_inner_polarTangent (θ φ : ℝ) : ⟪spherical θ φ, polarTangent θ φ⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, spherical, polarTangent, Fin.sum_univ_three]
  linear_combination (Real.cos θ * Real.sin θ) * Real.sin_sq_add_cos_sq φ

@[simp]
theorem spherical_inner_azimuthalTangent (θ φ : ℝ) :
    ⟪spherical θ φ, azimuthalTangent θ φ⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, spherical, azimuthalTangent, Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq φ]

@[simp]
theorem polarTangent_inner_azimuthalTangent (θ φ : ℝ) :
    ⟪polarTangent θ φ, azimuthalTangent θ φ⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, polarTangent, azimuthalTangent, Fin.sum_univ_three]
  ring

@[simp]
theorem spherical_inner_azimuthalDirection (θ φ : ℝ) :
    ⟪spherical θ φ, azimuthalDirection φ⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, spherical, azimuthalDirection, Fin.sum_univ_three]
  ring

@[simp]
theorem polarTangent_inner_azimuthalDirection (θ φ : ℝ) :
    ⟪polarTangent θ φ, azimuthalDirection φ⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, polarTangent, azimuthalDirection, Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq φ]

@[simp]
theorem azimuthalTangent_eq_smul (θ φ : ℝ) :
    azimuthalTangent θ φ = Real.sin θ • azimuthalDirection φ := by
  ext i
  fin_cases i <;> simp [azimuthalTangent, azimuthalDirection]

/-- The oriented orthonormal frame satisfies `n × n_θ = e_φ`. -/
@[simp]
theorem spherical_cross_polarTangent (θ φ : ℝ) :
    cross (spherical θ φ) (polarTangent θ φ) = azimuthalDirection φ := by
  ext i
  fin_cases i
  · simp [cross, cross_apply, spherical, polarTangent, azimuthalDirection]
    linear_combination (-Real.sin φ) * Real.sin_sq_add_cos_sq θ
  · simp [cross, cross_apply, spherical, polarTangent, azimuthalDirection]
    linear_combination Real.cos φ * Real.sin_sq_add_cos_sq θ
  · simp [cross, cross_apply, spherical, polarTangent, azimuthalDirection]
    ring

/-- The oriented orthonormal frame satisfies `n_θ × e_φ = n`. -/
@[simp]
theorem polarTangent_cross_azimuthalDirection (θ φ : ℝ) :
    cross (polarTangent θ φ) (azimuthalDirection φ) = spherical θ φ := by
  ext i
  fin_cases i
  · simp [cross, cross_apply, spherical, polarTangent, azimuthalDirection]
  · simp [cross, cross_apply, spherical, polarTangent, azimuthalDirection]
  · simp [cross, cross_apply, spherical, polarTangent, azimuthalDirection]
    linear_combination Real.cos θ * Real.sin_sq_add_cos_sq φ

/-- The oriented orthonormal frame satisfies `e_φ × n = n_θ`. -/
@[simp]
theorem azimuthalDirection_cross_spherical (θ φ : ℝ) :
    cross (azimuthalDirection φ) (spherical θ φ) = polarTangent θ φ := by
  ext i
  fin_cases i
  · simp [cross, cross_apply, spherical, polarTangent, azimuthalDirection]
    ring
  · simp [cross, cross_apply, spherical, polarTangent, azimuthalDirection]
    ring
  · simp [cross, cross_apply, spherical, polarTangent, azimuthalDirection]
    linear_combination (-Real.sin θ) * Real.sin_sq_add_cos_sq φ

/-- The cross product of the two tangent vectors is `sin θ` times the radial vector. -/
@[simp]
theorem polarTangent_cross_azimuthalTangent (θ φ : ℝ) :
    cross (polarTangent θ φ) (azimuthalTangent θ φ) = Real.sin θ • spherical θ φ := by
  ext i
  fin_cases i
  · simp [cross, cross_apply, spherical, polarTangent, azimuthalTangent]
  · simp [cross, cross_apply, spherical, polarTangent, azimuthalTangent]
  · simp [cross, cross_apply, spherical, polarTangent, azimuthalTangent]
    linear_combination (Real.sin θ * Real.cos θ) * Real.sin_sq_add_cos_sq φ

/-- The spherical coordinate area element in oriented triple-product form. -/
@[simp]
theorem spherical_inner_tangent_cross (θ φ : ℝ) :
    ⟪spherical θ φ, cross (polarTangent θ φ) (azimuthalTangent θ φ)⟫_ℝ = Real.sin θ := by
  rw [polarTangent_cross_azimuthalTangent, inner_smul_right]
  simp

@[simp]
theorem norm_polarTangent_cross_azimuthalTangent (θ φ : ℝ) :
    ‖cross (polarTangent θ φ) (azimuthalTangent θ φ)‖ = |Real.sin θ| := by
  rw [polarTangent_cross_azimuthalTangent, norm_smul, norm_spherical, mul_one,
    Real.norm_eq_abs]

theorem tangent_cross_ne_zero_iff (θ φ : ℝ) :
    cross (polarTangent θ φ) (azimuthalTangent θ φ) ≠ 0 ↔ Real.sin θ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_polarTangent_cross_azimuthalTangent]
  simp

/-- Nonvanishing of `sin θ` is exactly linear independence of the coordinate tangents. -/
theorem linearIndependent_tangents {θ : ℝ} (hθ : Real.sin θ ≠ 0) (φ : ℝ) :
    LinearIndependent ℝ ![polarTangent θ φ, azimuthalTangent θ φ] := by
  have hc : ofLp (polarTangent θ φ) ⨯₃ ofLp (azimuthalTangent θ φ) ≠ 0 := by
    rw [← ofLp_cross]
    exact (ofLp_injective 2).ne ((tangent_cross_ne_zero_iff θ φ).mpr hθ)
  have hli := crossProduct_ne_zero_iff_linearIndependent.mp hc
  apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  have heq :
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘
        ![polarTangent θ φ, azimuthalTangent θ φ] =
      ![ofLp (polarTangent θ φ), ofLp (azimuthalTangent θ φ)] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact hli

/-- Away from the poles, the coordinate frame is nondegenerate. -/
theorem tangent_cross_ne_zero (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    cross (polarTangent θ φ) (azimuthalTangent θ φ) ≠ 0 :=
  (tangent_cross_ne_zero_iff θ φ).mpr
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'

/-- Away from the poles, the oriented area element is strictly positive. -/
theorem spherical_inner_tangent_cross_pos (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    0 < ⟪spherical θ φ, cross (polarTangent θ φ) (azimuthalTangent θ φ)⟫_ℝ := by
  rw [spherical_inner_tangent_cross]
  exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2

/-- On the standard polar range the oriented area element is nonnegative. -/
theorem spherical_inner_tangent_cross_nonneg (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) (φ : ℝ) :
    0 ≤ ⟪spherical θ φ, cross (polarTangent θ φ) (azimuthalTangent θ φ)⟫_ℝ := by
  rw [spherical_inner_tangent_cross]
  exact Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2

/-- On the standard polar range, the tangent parallelogram has area `sin θ`. -/
theorem norm_tangent_cross_of_mem_Icc (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) (φ : ℝ) :
    ‖cross (polarTangent θ φ) (azimuthalTangent θ φ)‖ = Real.sin θ := by
  rw [norm_polarTangent_cross_azimuthalTangent,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]

@[simp]
theorem spherical_zero (φ : ℝ) : spherical 0 φ = northPole := by
  ext i
  fin_cases i <;> simp [spherical, northPole]

@[simp]
theorem spherical_pi (φ : ℝ) : spherical Real.pi φ = southPole := by
  ext i
  fin_cases i <;> simp [spherical, southPole]

@[simp]
theorem spherical_add_two_pi_left (θ φ : ℝ) : spherical (θ + 2 * Real.pi) φ = spherical θ φ := by
  simp [spherical, Real.sin_add_two_pi, Real.cos_add_two_pi]

@[simp]
theorem spherical_add_two_pi_right (θ φ : ℝ) : spherical θ (φ + 2 * Real.pi) = spherical θ φ := by
  simp [spherical, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- At a coordinate pole the azimuth has no effect on the radial vector. -/
theorem spherical_eq_of_sin_eq_zero {θ : ℝ} (hθ : Real.sin θ = 0) (φ : ℝ) :
    spherical θ φ = spherical θ 0 := by
  ext i
  fin_cases i <;> simp [spherical, hθ]

@[simp]
theorem spherical_eq_northPole_iff (θ φ : ℝ) : spherical θ φ = northPole ↔ Real.cos θ = 1 := by
  constructor
  · intro h
    have hz := congrArg (fun v : Vec3 => v 2) h
    simpa [spherical, northPole] using hz
  · intro hcos
    have hsin : Real.sin θ = 0 := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl hcos)
    ext i
    fin_cases i <;> simp [spherical, northPole, hsin, hcos]

@[simp]
theorem spherical_eq_southPole_iff (θ φ : ℝ) : spherical θ φ = southPole ↔ Real.cos θ = -1 := by
  constructor
  · intro h
    have hz := congrArg (fun v : Vec3 => v 2) h
    simpa [spherical, southPole] using hz
  · intro hcos
    have hsin : Real.sin θ = 0 := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inr hcos)
    ext i
    fin_cases i <;> simp [spherical, southPole, hsin, hcos]

end
end GeometricFlux.SphericalGeometry
