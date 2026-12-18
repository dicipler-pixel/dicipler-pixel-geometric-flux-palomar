module

public import GeometricFlux.BerryGauge
public import GeometricFlux.Pauli.Core
public import GeometricFlux.PauliEigenline
public import GeometricFlux.SphericalAnalysis
public import GeometricFlux.SphericalCurvature
public import GeometricFlux.SphericalGeometry
public import GeometricFlux.Winding
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

open Filter Matrix Complex
open scoped Topology ComplexConjugate

namespace GeometricFlux.CurvatureWinding

noncomputable section

open SphericalGeometry

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- Raw finite-spinor north section, definitionally matching `Challenge.north`. -/
def northRaw (θ φ : ℝ) : Fin 2 → ℂ :=
  ![-(Real.sin (θ / 2) : ℂ) * (Circle.exp (-φ) : ℂ), Real.cos (θ / 2)]

/-- Raw finite-spinor south section, definitionally matching `Challenge.south`. -/
def southRaw (θ φ : ℝ) : Fin 2 → ℂ :=
  ![-(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ) * PauliEigenline.transition φ]

/-- Raw finite-spinor real Berry connection `Re(i u† du)`. -/
def connectionRaw (u : ℝ → Fin 2 → ℂ) (φ : ℝ) : ℝ :=
  (I * ∑ j, conj (u φ j) * deriv (fun t => u t j) φ).re

theorem differentiableAt_northRaw_components (θ φ : ℝ) :
    ∀ j, DifferentiableAt ℝ (fun t => northRaw θ t j) φ := by
  intro j
  fin_cases j
  · exact (PauliEigenline.hasDerivAt_north_zero θ φ).differentiableAt
  · exact (PauliEigenline.hasDerivAt_north_one θ φ).differentiableAt

theorem differentiableAt_southRaw_components (θ φ : ℝ) :
    ∀ j, DifferentiableAt ℝ (fun t => southRaw θ t j) φ := by
  have heq : (fun t => PauliEigenline.transition t • PauliEigenline.north θ t) =
      PauliEigenline.south θ := by
    funext t
    exact (PauliEigenline.south_eq_transition_north θ t).symm
  have huS : DifferentiableAt ℝ (PauliEigenline.south θ) φ := by
    rw [← heq]
    exact ((PauliEigenline.hasDerivAt_transition φ).smul
      (PauliEigenline.differentiableAt_north θ φ).hasDerivAt).differentiableAt
  exact (differentiableAt_piLp 2).1 huS

@[simp] theorem connectionRaw_north (θ φ : ℝ) :
    connectionRaw (northRaw θ) φ = Real.sin (θ / 2) ^ 2 := by
  unfold connectionRaw
  rw [← PauliEigenline.connectionRe_toLp_apply (northRaw θ) φ
    (differentiableAt_northRaw_components θ φ)]
  exact PauliEigenline.connection_north θ φ

@[simp] theorem connectionRaw_south (θ φ : ℝ) :
    connectionRaw (southRaw θ) φ = -Real.cos (θ / 2) ^ 2 := by
  unfold connectionRaw
  rw [← PauliEigenline.connectionRe_toLp_apply (southRaw θ) φ
    (differentiableAt_southRaw_components θ φ)]
  exact PauliEigenline.connection_south θ φ

@[simp] theorem connectionRaw_north_sub_south (θ φ : ℝ) :
    connectionRaw (northRaw θ) φ - connectionRaw (southRaw θ) φ = 1 := by
  rw [connectionRaw_north, connectionRaw_south]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- The azimuthal reparametrization of degree `n`. -/
def degreeAzimuth (n : ℤ) (φ : ℝ) : ℝ := (n : ℝ) * φ

/-- The lower Pauli eigenline pulled back by the degree-`n` azimuthal suspension. -/
def twistedNorth (n : ℤ) (θ φ : ℝ) : Fin 2 → ℂ := northRaw θ (degreeAzimuth n φ)

/-- The southern chart of the same pulled-back eigenline. -/
def twistedSouth (n : ℤ) (θ φ : ℝ) : Fin 2 → ℂ := southRaw θ (degreeAzimuth n φ)

/-- The clutching phase of the pulled-back eigenline. -/
def twistedTransition (n : ℤ) (φ : ℝ) : Circle := Circle.exp (degreeAzimuth n φ)

/-- The curvature density pulled back by azimuthal suspension. -/
def twistedCurvatureDensity (n : ℤ) (θ : ℝ) : ℝ := (n : ℝ) * curvatureDensity θ

/-- The intrinsic angle loop representing the degree-`n` clutching phase. -/
def twistedTransitionAngleLoop (n : ℤ) : Path (0 : AddCircle (2 * Real.pi)) 0 :=
  AddCircle.zsmulLoop (2 * Real.pi) 0 n

/-- Reparametrizing a raw finite-spinor path by `φ ↦ nφ` scales its Berry
connection by `n`. This is the chain rule, not a new definition of connection. -/
theorem connection_degreeAzimuth (u : ℝ → Fin 2 → ℂ) (n : ℤ) (φ : ℝ)
    (hu : ∀ j, DifferentiableAt ℝ (fun t => u t j) (degreeAzimuth n φ)) :
    connectionRaw (fun t => u (degreeAzimuth n t)) φ =
      (n : ℝ) * connectionRaw u (degreeAzimuth n φ) := by
  have hγ : HasDerivAt (degreeAzimuth n) (n : ℝ) φ := by
    convert (hasDerivAt_id φ).const_smul (n : ℝ) using 1
    · rfl
    · simp
  have hucomp : ∀ j, DifferentiableAt ℝ
      (fun t => u (degreeAzimuth n t) j) φ := by
    intro j
    simpa only [Function.comp_def] using
      (hu j).comp φ hγ.differentiableAt
  have huE : DifferentiableAt ℝ (fun t => WithLp.toLp 2 (u t))
      (degreeAzimuth n φ) := (differentiableAt_piLp 2).2 hu
  unfold connectionRaw
  rw [← PauliEigenline.connectionRe_toLp_apply
    (fun t => u (degreeAzimuth n t)) φ hucomp]
  rw [← PauliEigenline.connectionRe_toLp_apply u (degreeAzimuth n φ) hu]
  simpa only [Function.comp_def] using
    Berry.connectionRe_comp huE.hasDerivAt hγ

@[simp] theorem connection_twistedNorth (n : ℤ) (θ φ : ℝ) :
    connectionRaw (twistedNorth n θ) φ = (n : ℝ) * Real.sin (θ / 2) ^ 2 := by
  change connectionRaw (fun t => northRaw θ (degreeAzimuth n t)) φ = _
  rw [connection_degreeAzimuth (northRaw θ) n φ
    (differentiableAt_northRaw_components θ _), connectionRaw_north]

@[simp] theorem connection_twistedSouth (n : ℤ) (θ φ : ℝ) :
    connectionRaw (twistedSouth n θ) φ = (n : ℝ) * (-Real.cos (θ / 2) ^ 2) := by
  change connectionRaw (fun t => southRaw θ (degreeAzimuth n t)) φ = _
  rw [connection_degreeAzimuth (southRaw θ) n φ
    (differentiableAt_southRaw_components θ _), connectionRaw_south]

/-- The scaled density is also the Pauli-projector curvature evaluated on the
pulled-back polar tangent and the `n`-scaled azimuthal tangent. -/
theorem spherical_curvature_twisted (n : ℤ) (θ φ : ℝ) :
    I * trace (Pauli.lowerProjector (WithLp.ofLp (spherical θ (degreeAzimuth n φ))) *
      (Pauli.lowerProjectorDeriv (WithLp.ofLp (polarTangent θ (degreeAzimuth n φ))) *
        Pauli.lowerProjectorDeriv ((n : ℝ) • WithLp.ofLp (azimuthalTangent θ (degreeAzimuth n φ))) -
      Pauli.lowerProjectorDeriv ((n : ℝ) • WithLp.ofLp (azimuthalTangent θ (degreeAzimuth n φ))) *
        Pauli.lowerProjectorDeriv (WithLp.ofLp (polarTangent θ (degreeAzimuth n φ))))) =
        (twistedCurvatureDensity n θ : ℂ) := by
  rw [Pauli.curvature]
  simp only [map_smul, dotProduct_smul, smul_eq_mul]
  rw [twistedCurvatureDensity]
  have h := SphericalGeometry.spherical_curvature θ (degreeAzimuth n φ)
  rw [Pauli.curvature] at h
  norm_cast at h ⊢
  linear_combination (n : ℝ) * h

@[simp] theorem twisted_connection_jump (n : ℤ) (θ φ : ℝ) :
    connectionRaw (twistedNorth n θ) φ - connectionRaw (twistedSouth n θ) φ = (n : ℝ) := by
  rw [connection_twistedNorth, connection_twistedSouth, ← mul_sub]
  have h := connectionRaw_north_sub_south θ (degreeAzimuth n φ)
  rw [connectionRaw_north, connectionRaw_south] at h
  rw [show Real.sin (θ / 2) ^ 2 - -Real.cos (θ / 2) ^ 2 = 1 by exact h]
  ring

/-- The pulled-back coordinate curvature is the polar derivative of the northern
Berry connection. -/
theorem hasDerivAt_connection_twistedNorth (n : ℤ) (θ φ : ℝ) :
    HasDerivAt (fun t => connectionRaw (twistedNorth n t) φ)
      (twistedCurvatureDensity n θ) θ := by
  have hfun : (fun t => connectionRaw (twistedNorth n t) φ) =
      (fun t => (n : ℝ) * ((1 - Real.cos t) / 2)) := by
    funext t
    rw [connection_twistedNorth]
    calc
      (n : ℝ) * Real.sin (t / 2) ^ 2 =
          (n : ℝ) * (1 / 2 - Real.cos (2 * (t / 2)) / 2) := by
            rw [Real.sin_sq_eq_half_sub]
      _ = (n : ℝ) * ((1 - Real.cos t) / 2) := by ring_nf
  rw [hfun]
  simpa [twistedCurvatureDensity, curvatureDensity] using
    ((((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).div_const 2).const_mul
      (n : ℝ))

@[simp] theorem windingNumber_twistedTransitionAngleLoop (n : ℤ) :
    AddCircle.windingNumber (.of (.mk (twistedTransitionAngleLoop n))) = n := by
  exact AddCircle.windingNumber_zsmulLoop 0 n

/-- Under the canonical circle homeomorphism, the intrinsic `n`-loop is exactly
the circle-valued clutching map of the twisted north/south sections. -/
theorem homeomorphCircle_twistedTransitionAngleLoop (n : ℤ) (t : unitInterval) :
    AddCircle.homeomorphCircle' (twistedTransitionAngleLoop n t) =
      twistedTransition n ((t : ℝ) * (2 * Real.pi)) := by
  rw [twistedTransitionAngleLoop, AddCircle.zsmulLoop_apply]
  convert AddCircle.homeomorphCircle'_apply_mk
    ((n : ℝ) * ((t : ℝ) * (2 * Real.pi))) using 1
  · simp
  · rfl

/-- Logarithmic winding density of a complex-valued circle representative. -/
def logWindingDensity (g : ℝ → ℂ) (φ : ℝ) : ℝ :=
  (-I * (conj (g φ) * deriv g φ)).re

/-- The logarithmic winding density of `exp (I χ)` is `χ'`. -/
theorem logWindingDensity_phase {χ : ℝ → ℝ} {χ' φ : ℝ}
    (hχ : HasDerivAt χ χ' φ) :
    logWindingDensity (Berry.phase χ) φ = χ' := by
  unfold logWindingDensity
  rw [(Berry.HasDerivAt.phase hχ).deriv]
  have hc : conj (Berry.phase χ φ) * Berry.phase χ φ = 1 :=
    Berry.conj_phase_mul_phase χ φ
  have he : conj (Berry.phase χ φ) *
      (Berry.phase χ φ * (I * (χ' : ℂ))) = I * (χ' : ℂ) := by
    calc
      _ = (conj (Berry.phase χ φ) * Berry.phase χ φ) * (I * (χ' : ℂ)) := by ring
      _ = _ := by rw [hc, one_mul]
  rw [he]
  simp

theorem hasDerivAt_degreeAzimuth (n : ℤ) (φ : ℝ) :
    HasDerivAt (degreeAzimuth n) (n : ℝ) φ := by
  convert (hasDerivAt_id φ).const_smul (n : ℝ) using 1
  · rfl
  · simp

theorem coe_twistedTransition_eq_phase (n : ℤ) :
    (fun φ => (twistedTransition n φ : ℂ)) = Berry.phase (degreeAzimuth n) := by
  funext φ
  simp [twistedTransition, degreeAzimuth, Berry.phase, Circle.coe_exp, mul_comm]

@[simp] theorem logWindingDensity_twistedTransition (n : ℤ) (φ : ℝ) :
    logWindingDensity (fun ψ => (twistedTransition n ψ : ℂ)) φ = (n : ℝ) := by
  rw [coe_twistedTransition_eq_phase]
  exact logWindingDensity_phase (hasDerivAt_degreeAzimuth n φ)

/-- The connection jump is literally the logarithmic derivative of the concrete
clutching representative. -/
theorem twisted_connection_jump_eq_logWindingDensity (n : ℤ) (θ φ : ℝ) :
    connectionRaw (twistedNorth n θ) φ - connectionRaw (twistedSouth n θ) φ =
      logWindingDensity (fun ψ => (twistedTransition n ψ : ℂ)) φ := by
  rw [twisted_connection_jump, logWindingDensity_twistedTransition]

/-- The southern twisted connection is the other polar primitive of curvature. -/
theorem hasDerivAt_connection_twistedSouth (n : ℤ) (θ φ : ℝ) :
    HasDerivAt (fun t => connectionRaw (twistedSouth n t) φ)
      (twistedCurvatureDensity n θ) θ := by
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (t / 2))
      (-Real.sin (θ / 2) / 2) θ := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id θ).div_const 2).cos
  have h := ((hcos.mul hcos).neg).const_mul (n : ℝ)
  have hs := Real.sin_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hs
  have hfun : (fun t => connectionRaw (twistedSouth n t) φ) =
      (fun t => (n : ℝ) * (-(Real.cos (t / 2) * Real.cos (t / 2)))) := by
    funext t
    simp only [connection_twistedSouth, pow_two]
  rw [hfun]
  convert h using 1
  simp only [twistedCurvatureDensity, curvatureDensity]
  rw [hs]
  ring

private theorem twistedCurvatureDensity_intervalIntegrable (n : ℤ) (a b : ℝ) :
    IntervalIntegrable (twistedCurvatureDensity n) MeasureTheory.volume a b := by
  apply Continuous.intervalIntegrable
  unfold twistedCurvatureDensity curvatureDensity
  fun_prop

/-- Arbitrary-latitude FTC: total pulled-back polar curvature is the connection
jump. This proof does not evaluate the spherical flux. -/
theorem polar_flux_twisted_eq_connection_jump (n : ℤ) (θ₀ φ : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, twistedCurvatureDensity n θ) =
      connectionRaw (twistedNorth n θ₀) φ - connectionRaw (twistedSouth n θ₀) φ := by
  have hN := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := θ₀)
    (fun x _ => hasDerivAt_connection_twistedNorth n x 0)
    (twistedCurvatureDensity_intervalIntegrable n 0 θ₀)
  have hS := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := θ₀) (b := Real.pi)
    (fun x _ => hasDerivAt_connection_twistedSouth n x 0)
    (twistedCurvatureDensity_intervalIntegrable n θ₀ Real.pi)
  have hsplit :
      (∫ θ in (0 : ℝ)..θ₀, twistedCurvatureDensity n θ) +
        (∫ θ in θ₀..Real.pi, twistedCurvatureDensity n θ) =
      connectionRaw (twistedNorth n θ₀) 0 - connectionRaw (twistedSouth n θ₀) 0 := by
    rw [hN, hS]
    have hn0 : connectionRaw (twistedNorth n 0) 0 = 0 := by simp
    have hsπ : connectionRaw (twistedSouth n Real.pi) 0 = 0 := by simp
    rw [hn0, hsπ]
    ring
  calc
    (∫ θ in (0 : ℝ)..Real.pi, twistedCurvatureDensity n θ) =
        (∫ θ in (0 : ℝ)..θ₀, twistedCurvatureDensity n θ) +
          (∫ θ in θ₀..Real.pi, twistedCurvatureDensity n θ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (twistedCurvatureDensity_intervalIntegrable n 0 θ₀)
        (twistedCurvatureDensity_intervalIntegrable n θ₀ Real.pi)).symm
    _ = connectionRaw (twistedNorth n θ₀) 0 - connectionRaw (twistedSouth n θ₀) 0 := hsplit
    _ = connectionRaw (twistedNorth n θ₀) φ - connectionRaw (twistedSouth n θ₀) φ := by
      simp only [connection_twistedNorth, connection_twistedSouth]

/-- Pulled-back curvature integral equals the connection boundary integral at
any fixed latitude. -/
theorem sphericalFlux_twisted_eq_connection_boundary (n : ℤ) (θ₀ : ℝ) :
    sphericalFlux (twistedCurvatureDensity n) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (connectionRaw (twistedNorth n θ₀) φ - connectionRaw (twistedSouth n θ₀) φ) := by
  unfold sphericalFlux
  apply intervalIntegral.integral_congr
  intro φ _
  exact polar_flux_twisted_eq_connection_jump n θ₀ φ

/-- The same curvature integral is the logarithmic-winding integral of the
concrete clutching representative. -/
theorem sphericalFlux_twisted_eq_logWindingDensity_integral (n : ℤ) (θ₀ : ℝ) :
    sphericalFlux (twistedCurvatureDensity n) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        logWindingDensity (fun ψ => (twistedTransition n ψ : ℂ)) φ := by
  rw [sphericalFlux_twisted_eq_connection_boundary n θ₀]
  apply intervalIntegral.integral_congr
  intro φ _
  exact twisted_connection_jump_eq_logWindingDensity n θ₀ φ

/-- Structural all-degree correspondence. The first equality is FTC on the two
caps; the second is the pointwise gauge/logarithmic-derivative identity followed
by the canonical intrinsic-winding evaluation. -/
theorem structural_curvature_winding_correspondence (n : ℤ) (θ₀ : ℝ) :
    sphericalFlux (twistedCurvatureDensity n) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (connectionRaw (twistedNorth n θ₀) φ - connectionRaw (twistedSouth n θ₀) φ)) ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (connectionRaw (twistedNorth n θ₀) φ - connectionRaw (twistedSouth n θ₀) φ)) =
        2 * Real.pi *
          (AddCircle.windingNumber (.of (.mk (twistedTransitionAngleLoop n))) : ℝ) := by
  constructor
  · exact sphericalFlux_twisted_eq_connection_boundary n θ₀
  · calc
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (connectionRaw (twistedNorth n θ₀) φ - connectionRaw (twistedSouth n θ₀) φ)) =
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            logWindingDensity (fun ψ => (twistedTransition n ψ : ℂ)) φ := by
        apply intervalIntegral.integral_congr
        intro φ _
        exact twisted_connection_jump_eq_logWindingDensity n θ₀ φ
      _ = 2 * Real.pi * (n : ℝ) := by
        simp_rw [logWindingDensity_twistedTransition]
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul, sub_zero]
      _ = 2 * Real.pi *
          (AddCircle.windingNumber (.of (.mk (twistedTransitionAngleLoop n))) : ℝ) := by
        rw [windingNumber_twistedTransitionAngleLoop]

/-- Normalized pulled-back curvature is exactly the intrinsic integer, obtained
from the structural correspondence rather than from separate flux evaluation. -/
theorem normalizedFlux_twisted_eq_windingNumber (n : ℤ) (θ₀ : ℝ) :
    normalizedFlux (twistedCurvatureDensity n) =
      (AddCircle.windingNumber (.of (.mk (twistedTransitionAngleLoop n))) : ℝ) := by
  have h := structural_curvature_winding_correspondence n θ₀
  rw [normalizedFlux, h.1, h.2]
  field_simp [Real.pi_ne_zero]

/-- The degree-one structural correspondence for the originally selected data,
again at arbitrary latitude rather than only at the equator. -/
theorem structural_curvature_winding_correspondence_degree_one (θ₀ : ℝ) :
    sphericalFlux curvatureDensity =
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (connectionRaw (northRaw θ₀) φ - connectionRaw (southRaw θ₀) φ)) ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (connectionRaw (northRaw θ₀) φ - connectionRaw (southRaw θ₀) φ)) =
        2 * Real.pi *
          (AddCircle.windingNumber (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) : ℝ) := by
  have hN : twistedNorth 1 = northRaw := by
    funext θ φ
    simp [twistedNorth, degreeAzimuth]
  have hS : twistedSouth 1 = southRaw := by
    funext θ φ
    simp [twistedSouth, degreeAzimuth]
  have hF : twistedCurvatureDensity 1 = curvatureDensity := by
    funext θ
    simp [twistedCurvatureDensity]
  have hL : twistedTransitionAngleLoop 1 = GeometricFlux.exponentialLoop (2 * Real.pi) := rfl
  have h := structural_curvature_winding_correspondence 1 θ₀
  rw [hN, hS, hF, hL] at h
  exact h

/-- The selected normalized curvature integral is the intrinsic winding number
of its concrete transition loop. -/
theorem normalizedFlux_curvatureDensity_eq_windingNumber :
    normalizedFlux curvatureDensity =
      (AddCircle.windingNumber
        (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) : ℝ) := by
  have hF : twistedCurvatureDensity 1 = curvatureDensity := by
    funext θ
    simp [twistedCurvatureDensity]
  have hL : twistedTransitionAngleLoop 1 = GeometricFlux.exponentialLoop (2 * Real.pi) := rfl
  have h := normalizedFlux_twisted_eq_windingNumber 1 (Real.pi / 2)
  rw [hF, hL] at h
  exact h

end

end GeometricFlux.CurvatureWinding
