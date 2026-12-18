module

public import GeometricFlux.SphericalGeometry
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spherical coordinate derivatives and geometric flux

The spherical chart and its tangent frame are defined in
`GeometricFlux.SphericalGeometry`.  This file supplies their coordinate
derivatives and the elementary integrals used for the lower Pauli projector's
flux.  `WithLp.ofLp` is the sole conversion from the Euclidean chart to the
plain coordinate vectors consumed by the matrix API.
-/

@[expose] public section

open Matrix WithLp
open scoped Matrix InnerProductSpace

namespace GeometricFlux.SphericalGeometry

noncomputable section

/-- The polar derivative of the canonical spherical chart, in plain coordinates. -/
theorem hasDerivAt_spherical_coordinates_theta (θ φ : ℝ) :
    HasDerivAt (fun t => ofLp (spherical t φ)) (ofLp (polarTangent θ φ)) θ := by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · simpa [spherical, polarTangent] using
      (Real.hasDerivAt_sin θ).mul_const (Real.cos φ)
  · simpa [spherical, polarTangent] using
      (Real.hasDerivAt_sin θ).mul_const (Real.sin φ)
  · simpa [spherical, polarTangent] using Real.hasDerivAt_cos θ

/-- The azimuthal derivative of the canonical spherical chart, in plain coordinates. -/
theorem hasDerivAt_spherical_coordinates_phi (θ φ : ℝ) :
    HasDerivAt (fun t => ofLp (spherical θ t)) (ofLp (azimuthalTangent θ φ)) φ := by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · simpa [spherical, azimuthalTangent] using
      (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
  · simpa [spherical, azimuthalTangent] using
      (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
  · simpa [spherical, azimuthalTangent] using hasDerivAt_const φ (Real.cos θ)

/-- The canonical spherical chart has unit coordinate dot product with itself. -/
@[simp] theorem spherical_coordinates_dot_self (θ φ : ℝ) :
    ofLp (spherical θ φ) ⬝ᵥ ofLp (spherical θ φ) = 1 := by
  have hθ := Real.sin_sq_add_cos_sq θ
  have hφ := Real.sin_sq_add_cos_sq φ
  simp [spherical]
  nlinarith

/-- The oriented spherical triple product is `sin θ`. -/
theorem spherical_coordinates_triple_product (θ φ : ℝ) :
    ofLp (spherical θ φ) ⬝ᵥ
      (ofLp (polarTangent θ φ) ⨯₃ ofLp (azimuthalTangent θ φ)) = Real.sin θ := by
  simpa only [inner_eq_dotProduct, ofLp_cross] using spherical_inner_tangent_cross θ φ

/-- The lower-projector Berry curvature density in spherical coordinates. -/
def curvatureDensity (θ : ℝ) : ℝ := Real.sin θ / 2

open intervalIntegral

/-- Iterated coordinate flux in the orientation `dθ ∧ dφ`. -/
def sphericalFlux (f : ℝ → ℝ) : ℝ :=
  ∫ _φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, f θ

/-- Coordinate flux divided by `2π`; this alone does not construct a Chern class. -/
def normalizedFlux (f : ℝ → ℝ) : ℝ := sphericalFlux f / (2 * Real.pi)

@[simp] theorem integral_curvatureDensity :
    (∫ θ in (0 : ℝ)..Real.pi, curvatureDensity θ) = 1 := by
  simp [curvatureDensity, integral_div, integral_sin]

@[simp] theorem sphericalFlux_curvatureDensity :
    sphericalFlux curvatureDensity = 2 * Real.pi := by
  simp [sphericalFlux]

@[simp] theorem normalizedFlux_curvatureDensity :
    normalizedFlux curvatureDensity = 1 := by
  rw [normalizedFlux, sphericalFlux_curvatureDensity]
  exact div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero)

end

end GeometricFlux.SphericalGeometry
