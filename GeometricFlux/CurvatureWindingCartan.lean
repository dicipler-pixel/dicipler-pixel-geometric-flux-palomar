module

public import GeometricFlux.BerryGauge
public import GeometricFlux.CurvatureWinding
public import GeometricFlux.Pauli.Core
public import GeometricFlux.PauliEigenline
public import GeometricFlux.SphericalAnalysis
public import GeometricFlux.SphericalCurvature
public import GeometricFlux.SphericalGeometry
public import GeometricFlux.Winding

@[expose] public section

open Filter Matrix Complex
open scoped Topology ComplexConjugate

namespace GeometricFlux.CurvatureWindingCartan

noncomputable section

open CurvatureWinding SphericalGeometry

/-- The polar coefficient of the Berry connection, written using the same
one-variable `connectionRaw` API by varying the polar coordinate. -/
def connectionTheta (u : ℝ → ℝ → Fin 2 → ℂ) (θ φ : ℝ) : ℝ :=
  connectionRaw (fun t => u t φ) θ

/-- The azimuthal coefficient of the Berry connection. -/
def connectionPhi (u : ℝ → ℝ → Fin 2 → ℂ) (θ φ : ℝ) : ℝ :=
  connectionRaw (u θ) φ

/-- The `θφ` coefficient of the exterior derivative of the two-coordinate
Berry one-form: `∂θ Aφ - ∂φ Aθ`. -/
def coordinateCurvature (u : ℝ → ℝ → Fin 2 → ℂ) (θ φ : ℝ) : ℝ :=
  deriv (fun t => connectionPhi u t φ) θ -
    deriv (fun t => connectionTheta u θ t) φ

lemma hasDerivAt_connectionPhi_north (θ φ : ℝ) :
    HasDerivAt (fun t => connectionPhi northRaw t φ) (curvatureDensity θ) θ := by
  have hfun : (fun t => connectionPhi northRaw t φ) = fun t => (1 - Real.cos t) / 2 := by
    funext t
    rw [connectionPhi, connectionRaw_north]
    calc
      Real.sin (t / 2) ^ 2 = 1 / 2 - Real.cos (2 * (t / 2)) / 2 :=
        Real.sin_sq_eq_half_sub _
      _ = (1 - Real.cos t) / 2 := by ring_nf
  rw [hfun]
  simpa [curvatureDensity] using
    (((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).div_const 2)

/-- The polar derivative of the northern connection is the selected spherical
curvature density, at every azimuth rather than only at `φ = 0`. -/
lemma deriv_connectionPhi_north (θ φ : ℝ) :
    deriv (fun t => connectionPhi northRaw t φ) θ = curvatureDensity θ :=
  (hasDerivAt_connectionPhi_north θ φ).deriv

lemma hasDerivAt_north_zero_theta (θ φ : ℝ) :
    HasDerivAt (fun t => northRaw t φ 0)
      ((-(Real.cos (θ / 2) * (1 / 2) : ℝ) : ℂ) * (Circle.exp (-φ) : ℂ)) θ := by
  have ht : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have hs := ht.sin.ofReal_comp.neg.mul_const (Circle.exp (-φ) : ℂ)
  simpa only [northRaw, Matrix.cons_val_zero] using! hs

lemma hasDerivAt_north_one_theta (θ φ : ℝ) :
    HasDerivAt (fun t => northRaw t φ 1)
      ((-(Real.sin (θ / 2) * (1 / 2) : ℝ) : ℂ)) θ := by
  have ht : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have hc := ht.cos.ofReal_comp
  simp only [northRaw, Matrix.cons_val_one, Matrix.cons_val_zero]
  convert hc using 1
  simp

/-- In the northern gauge the polar coefficient of the Berry connection
vanishes identically. -/
@[simp] lemma connectionTheta_north (θ φ : ℝ) :
    connectionTheta northRaw θ φ = 0 := by
  unfold connectionTheta connectionRaw
  change (I * ∑ j, conj (northRaw θ φ j) * deriv (fun t => northRaw t φ j) θ).re = 0
  simp only [Fin.sum_univ_two]
  rw [(hasDerivAt_north_zero_theta θ φ).deriv,
    (hasDerivAt_north_one_theta θ φ).deriv]
  simp only [northRaw, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hz : conj (Circle.exp (-φ) : ℂ) * (Circle.exp (-φ) : ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]
    norm_num
  rw [show conj (-(Real.sin (θ / 2) : ℂ) * (Circle.exp (-φ) : ℂ)) *
        ((-(Real.cos (θ / 2) * (1 / 2) : ℝ) : ℂ) * (Circle.exp (-φ) : ℂ)) =
      (-(Real.sin (θ / 2) : ℂ)) * (-(Real.cos (θ / 2) * (1 / 2) : ℝ) : ℂ) by
    calc
      _ = ((-(Real.sin (θ / 2) : ℂ)) * (-(Real.cos (θ / 2) * (1 / 2) : ℝ) : ℂ)) *
          (conj (Circle.exp (-φ) : ℂ) * (Circle.exp (-φ) : ℂ)) := by
            simp only [map_mul, map_neg, Complex.conj_ofReal]
            ring
      _ = _ := by rw [hz, mul_one]]
  simp only [Complex.conj_ofReal, Complex.I_mul_re, Complex.add_im,
    Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The northern chart satisfies the coordinate Cartan identity
`∂θ Aφ - ∂φ Aθ = Fθφ`. -/
@[simp] lemma coordinateCurvature_north (θ φ : ℝ) :
    coordinateCurvature northRaw θ φ = curvatureDensity θ := by
  unfold coordinateCurvature
  rw [deriv_connectionPhi_north]
  have hzero : (fun t => connectionTheta northRaw θ t) = fun _ => 0 := by
    funext t
    exact connectionTheta_north θ t
  rw [hzero]
  simp

/-- The Pauli projector curvature is exactly the exterior derivative of the
actual northern Berry connection, not merely an independently postulated
scalar density. -/
theorem spherical_curvature_from_connection (θ φ : ℝ) :
    I * trace (Pauli.lowerProjector (WithLp.ofLp (spherical θ φ)) *
      (Pauli.lowerProjectorDeriv (WithLp.ofLp (polarTangent θ φ)) *
        Pauli.lowerProjectorDeriv (WithLp.ofLp (azimuthalTangent θ φ)) -
      Pauli.lowerProjectorDeriv (WithLp.ofLp (azimuthalTangent θ φ)) *
        Pauli.lowerProjectorDeriv (WithLp.ofLp (polarTangent θ φ)))) =
      (coordinateCurvature northRaw θ φ : ℂ) := by
  rw [coordinateCurvature_north]
  exact SphericalGeometry.spherical_curvature θ φ

/-- The north-minus-south Berry connection on the equator. -/
def equatorialConnectionJump (φ : ℝ) : ℝ :=
  connectionPhi northRaw (Real.pi / 2) φ - connectionPhi southRaw (Real.pi / 2) φ

@[simp] lemma equatorialConnectionJump_apply (φ : ℝ) :
    equatorialConnectionJump φ = 1 := by
  exact connectionRaw_north_sub_south (Real.pi / 2) φ

/-- The equatorial jump integral computes the same coordinate flux obtained
from the derived Berry curvature. -/
lemma sphericalFlux_coordinateCurvature_eq_jumpIntegral (φ : ℝ) :
    sphericalFlux (fun θ => coordinateCurvature northRaw θ φ) =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), equatorialConnectionJump ψ := by
  have hcurv : (fun θ => coordinateCurvature northRaw θ φ) = curvatureDensity := by
    funext θ
    exact coordinateCurvature_north θ φ
  rw [hcurv, sphericalFlux_curvatureDensity]
  simp_rw [equatorialConnectionJump_apply]
  rw [intervalIntegral.integral_const]
  simp

local instance : Fact (0 < 2 * Real.pi) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- The boundary connection jump is `2π` times the intrinsic winding number. -/
lemma jumpIntegral_eq_two_pi_mul_winding :
    (∫ ψ in (0 : ℝ)..(2 * Real.pi), equatorialConnectionJump ψ) =
      2 * Real.pi *
        (AddCircle.windingNumber
          (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) : ℝ) := by
  rw [GeometricFlux.windingNumber_exponentialLoop]
  simp_rw [equatorialConnectionJump_apply]
  rw [intervalIntegral.integral_const]
  simp

/-- **Concrete curvature--jump--winding correspondence.** The flux of the
curvature obtained by differentiating the northern Berry connection equals
`2π` times the intrinsic winding number of the clutching loop. -/
theorem sphericalFlux_coordinateCurvature_eq_two_pi_mul_winding (φ : ℝ) :
    sphericalFlux (fun θ => coordinateCurvature northRaw θ φ) =
      2 * Real.pi *
        (AddCircle.windingNumber
          (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) : ℝ) := by
  rw [sphericalFlux_coordinateCurvature_eq_jumpIntegral]
  exact jumpIntegral_eq_two_pi_mul_winding

/-- Normalized form of the same identity, with no independent numerical flux
hypothesis. -/
theorem normalizedFlux_coordinateCurvature_eq_winding (φ : ℝ) :
    normalizedFlux (fun θ => coordinateCurvature northRaw θ φ) =
      (AddCircle.windingNumber
        (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) : ℝ) := by
  have hcurv : (fun θ => coordinateCurvature northRaw θ φ) = curvatureDensity := by
    funext θ
    exact coordinateCurvature_north θ φ
  rw [hcurv, normalizedFlux_curvatureDensity, GeometricFlux.windingNumber_exponentialLoop]
  norm_num

end

end GeometricFlux.CurvatureWindingCartan

namespace Berry

noncomputable section

open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E]

/-- Differentiate a parameter-dependent Berry connection while keeping its
path-evaluation point fixed. -/
lemma hasDerivAt_connectionRe_family_at
    (u : ℝ → ℝ → E) (x s : ℝ) {u' v' : E}
    (hu : HasDerivAt (fun t => u t x) u' s)
    (hv : HasDerivAt (fun t => deriv (u t) x) v' s) :
    HasDerivAt (fun t => Berry.connectionRe (u t) x)
      (I * (inner ℂ (u s x) v' + inner ℂ u' (deriv (u s) x))).re s := by
  unfold Berry.connectionRe Berry.connection
  have hinner := hu.inner ℂ hv
  have hmul := hinner.const_mul I
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hmul
  simpa only [Function.comp_apply, Complex.reCLM_apply] using! hre

/-- Polar coefficient of the Berry connection of a two-parameter section. -/
def polarConnection (u : ℝ → ℝ → E) (θ φ : ℝ) : ℝ :=
  Berry.connectionRe (fun t => u t φ) θ

/-- Azimuthal coefficient of the Berry connection of a two-parameter section. -/
def azimuthalConnection (u : ℝ → ℝ → E) (θ φ : ℝ) : ℝ :=
  Berry.connectionRe (u θ) φ

/-- The `θφ` coefficient of the exterior derivative of the Berry one-form. -/
def twoParameterCurvature (u : ℝ → ℝ → E) (θ φ : ℝ) : ℝ :=
  deriv (fun t => azimuthalConnection u t φ) θ -
    deriv (fun t => polarConnection u θ t) φ

/-- **General coordinate Cartan formula for a Berry connection.**

Only local first-derivative witnesses for the section and its coordinate
derivative paths are required, together with equality of the mixed second
derivatives. No finite dimension, eigenvalue equation, or normalization is
used in this analytic identity. -/
theorem twoParameterCurvature_eq_inner
    (u : ℝ → ℝ → E) (θ φ : ℝ) (uθ uφ uθφ uφθ : E)
    (hθ : HasDerivAt (fun t => u t φ) uθ θ)
    (hφ : HasDerivAt (fun t => u θ t) uφ φ)
    (hθφ : HasDerivAt (fun t => deriv (u t) φ) uθφ θ)
    (hφθ : HasDerivAt (fun t => deriv (fun s => u s t) θ) uφθ φ)
    (hmixed : uθφ = uφθ) :
    twoParameterCurvature u θ φ =
      (I * (inner ℂ uθ uφ - inner ℂ uφ uθ)).re := by
  have hφ' : HasDerivAt (fun t => azimuthalConnection u t φ)
      (I * (inner ℂ (u θ φ) uθφ + inner ℂ uθ (deriv (u θ) φ))).re θ := by
    exact hasDerivAt_connectionRe_family_at u φ θ hθ hθφ
  have hθ' : HasDerivAt (fun t => polarConnection u θ t)
      (I * (inner ℂ (u θ φ) uφθ + inner ℂ uφ (deriv (fun s => u s φ) θ))).re φ := by
    exact hasDerivAt_connectionRe_family_at (fun t s => u s t) θ φ hφ hφθ
  unfold twoParameterCurvature
  rw [hφ'.deriv, hθ'.deriv, hθ.deriv, hφ.deriv, hmixed]
  rw [← Complex.sub_re]
  congr 1
  ring

/-- The same formula as `-2 Im ⟪uθ, uφ⟫`, the familiar real Berry-curvature
expression. -/
theorem twoParameterCurvature_eq_neg_two_im
    (u : ℝ → ℝ → E) (θ φ : ℝ) (uθ uφ uθφ uφθ : E)
    (hθ : HasDerivAt (fun t => u t φ) uθ θ)
    (hφ : HasDerivAt (fun t => u θ t) uφ φ)
    (hθφ : HasDerivAt (fun t => deriv (u t) φ) uθφ θ)
    (hφθ : HasDerivAt (fun t => deriv (fun s => u s t) θ) uφθ φ)
    (hmixed : uθφ = uφθ) :
    twoParameterCurvature u θ φ = -2 * (inner ℂ uθ uφ).im := by
  rw [twoParameterCurvature_eq_inner u θ φ uθ uφ uθφ uφθ hθ hφ hθφ hφθ hmixed]
  have hc : inner ℂ uφ uθ = conj (inner ℂ uθ uφ) :=
    (inner_conj_symm uφ uθ).symm
  rw [hc]
  simp only [Complex.I_mul_re, Complex.sub_im, Complex.conj_im]
  ring

end

end Berry
