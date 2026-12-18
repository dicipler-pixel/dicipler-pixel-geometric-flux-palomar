module

public import GeometricFlux.BerryGauge
public import GeometricFlux.CylinderStokes
public import GeometricFlux.PauliEigenline
public import GeometricFlux.SphericalAnalysis
public import GeometricFlux.Winding

@[expose] public section

open Filter Matrix Complex
open scoped Topology ComplexConjugate
open unitInterval

namespace GeometricFlux.GaugeWinding

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The integral of a Berry gauge jump is the intrinsic winding number of any
loop with the corresponding differentiable real lift. -/
theorem integral_connectionRe_sub_gauge_eq_two_pi_mul_winding
    {p : ℝ} [hp : Fact (0 < p)] {x : AddCircle p}
    (γ : Path x x) (lift : C(I, ℝ))
    (hlift : ((↑) : ℝ → AddCircle p) ∘ lift = γ)
    (χ : ℝ → ℝ) (u : ℝ → E)
    (hχ : Differentiable ℝ χ) (hχ' : Continuous (deriv χ))
    (hu : Differentiable ℝ u) (hun : Berry.IsNormalized u)
    (hχ_lift : ∀ t : I, χ t = (2 * Real.pi / p) * lift t) :
    ∫ t in (0 : ℝ)..1,
        (Berry.connectionRe u t - Berry.connectionRe (Berry.gauge χ u) t) =
      2 * Real.pi * (AddCircle.windingNumber (.of (.mk γ)) : ℝ) := by
  have hdiff : (fun t => Berry.connectionRe u t -
      Berry.connectionRe (Berry.gauge χ u) t) = deriv χ := by
    funext t
    exact Berry.connectionRe_sub_gauge (hχ t).hasDerivAt (hu t).hasDerivAt (hun t)
  rw [hdiff, intervalIntegral.integral_deriv_eq_sub (fun t _ => hχ t)
    (hχ'.intervalIntegrable 0 1)]
  have hχ0 : χ 0 = (2 * Real.pi / p) * lift 0 := by
    simpa using hχ_lift 0
  have hχ1 : χ 1 = (2 * Real.pi / p) * lift 1 := by
    simpa using hχ_lift 1
  rw [hχ0, hχ1, AddCircle.windingNumber_eq_div γ lift hlift]
  field_simp [hp.out.ne', Real.pi_ne_zero]

/-- Normalized form of the arbitrary-loop gauge/winding correspondence. -/
theorem normalized_gauge_integral_eq_winding
    {p : ℝ} [hp : Fact (0 < p)] {x : AddCircle p}
    (γ : Path x x) (lift : C(I, ℝ))
    (hlift : ((↑) : ℝ → AddCircle p) ∘ lift = γ)
    (χ : ℝ → ℝ) (u : ℝ → E)
    (hχ : Differentiable ℝ χ) (hχ' : Continuous (deriv χ))
    (hu : Differentiable ℝ u) (hun : Berry.IsNormalized u)
    (hχ_lift : ∀ t : I, χ t = (2 * Real.pi / p) * lift t) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..1,
        (Berry.connectionRe u t - Berry.connectionRe (Berry.gauge χ u) t) =
      (AddCircle.windingNumber (.of (.mk γ)) : ℝ) := by
  rw [integral_connectionRe_sub_gauge_eq_two_pi_mul_winding γ lift hlift χ u hχ hχ'
    hu hun hχ_lift]
  field_simp [Real.pi_ne_zero]

/-- The angle of the selected unit-interval angle loop. -/
def scaledPhase (t : ℝ) : ℝ := t * (2 * Real.pi)

/-- North Pauli frame along the selected angle loop. -/
def scaledNorth (θ : ℝ) : ℝ → PauliEigenline.Spinor 2 :=
  fun t => PauliEigenline.north θ (scaledPhase t)

/-- South Pauli frame along the selected angle loop. -/
def scaledSouth (θ : ℝ) : ℝ → PauliEigenline.Spinor 2 :=
  fun t => PauliEigenline.south θ (scaledPhase t)

@[simp] theorem gauge_scaledNorth (θ : ℝ) :
    Berry.gauge scaledPhase (scaledNorth θ) = scaledSouth θ := by
  funext t
  change Berry.phase scaledPhase t • PauliEigenline.north θ (scaledPhase t) =
    PauliEigenline.south θ (scaledPhase t)
  rw [PauliEigenline.south_eq_transition_north]
  congr 1
  simp [Berry.phase, PauliEigenline.transition, Circle.coe_exp, mul_comm]

theorem differentiable_scaledNorth (θ : ℝ) : Differentiable ℝ (scaledNorth θ) := by
  intro t
  exact (PauliEigenline.differentiableAt_north θ (scaledPhase t)).comp t
    (by unfold scaledPhase; fun_prop)

theorem isNormalized_scaledNorth (θ : ℝ) : Berry.IsNormalized (scaledNorth θ) :=
  fun t => PauliEigenline.isNormalized_north θ (scaledPhase t)

local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- The actual Pauli north/south jump along the angle loop has integral `2π`
times its intrinsic winding number. This holds at every fixed latitude. -/
theorem integral_scaledNorth_sub_scaledSouth_eq_two_pi_mul_winding (θ : ℝ) :
    ∫ t in (0 : ℝ)..1,
        (Berry.connectionRe (scaledNorth θ) t -
          Berry.connectionRe (scaledSouth θ) t) =
      2 * Real.pi *
        (AddCircle.windingNumber (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) : ℝ) := by
  let lift : C(I, ℝ) := ⟨fun t => scaledPhase t, by unfold scaledPhase; fun_prop⟩
  have hlift : ((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ lift =
      GeometricFlux.exponentialLoop (2 * Real.pi) := by
    funext t
    simp [lift, GeometricFlux.exponentialLoop, AddCircle.zsmulLoop, scaledPhase]
  have hderiv : deriv scaledPhase = fun _ => 2 * Real.pi := by
    funext t
    change deriv (fun y : ℝ => y * (2 * Real.pi)) t = 2 * Real.pi
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id t).mul_const (2 * Real.pi)).deriv
  have hχ' : Continuous (deriv scaledPhase) := by
    rw [hderiv]
    exact continuous_const
  have hχ_lift : ∀ t : I, scaledPhase t =
      (2 * Real.pi / (2 * Real.pi)) * lift t := by
    intro t
    dsimp only [lift]
    change scaledPhase (t : ℝ) = (2 * Real.pi / (2 * Real.pi)) * scaledPhase (t : ℝ)
    rw [div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero), one_mul]
  have h := integral_connectionRe_sub_gauge_eq_two_pi_mul_winding
    (GeometricFlux.exponentialLoop (2 * Real.pi)) lift hlift scaledPhase (scaledNorth θ)
    (by unfold scaledPhase; fun_prop) hχ' (differentiable_scaledNorth θ)
    (isNormalized_scaledNorth θ) hχ_lift
  rw [gauge_scaledNorth] at h
  exact h

/-- The selected spherical curvature flux is the equatorial Pauli connection
jump around the intrinsic angle loop, proved by combining two-hemisphere Stokes
with the general gauge-lift winding theorem. -/
theorem sphericalFlux_curvatureDensity_eq_equatorial_gauge_integral :
    SphericalGeometry.sphericalFlux SphericalGeometry.curvatureDensity =
      ∫ t in (0 : ℝ)..1,
        (Berry.connectionRe (scaledNorth (Real.pi / 2)) t -
          Berry.connectionRe (scaledSouth (Real.pi / 2)) t) := by
  rw [CylinderStokes.sphericalFlux_eq_two_pi_mul_windingNumber,
    ← integral_scaledNorth_sub_scaledSouth_eq_two_pi_mul_winding (Real.pi / 2)]

end

end GeometricFlux.GaugeWinding
