module

public import GeometricFlux.CurvatureWinding
public import GeometricFlux.SphericalAnalysis
public import GeometricFlux.Winding

/-!
# Sharpness audit for a curvature--winding correspondence

This file separates two issues:

* the selected Pauli data do have explicit equalities joining flux, the
  equatorial connection coefficient, and the winding of the canonical loop;
* arbitrary densities and arbitrary `AddCircle` loops satisfy no such
  relationship. In particular, a fixed numerical equality is not a general
  quantization theorem without an extra geometric/Stokes hypothesis.
-/

@[expose] public section

open Filter Matrix Complex
open scoped Topology ComplexConjugate

namespace GeometricFlux.CurvatureWindingAudit

noncomputable section

open CurvatureWinding SphericalGeometry

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The outer azimuthal integral in `sphericalFlux` is integration of a
constant, for every (not necessarily integrable) real function `f`. -/
theorem sphericalFlux_eq_two_pi_mul_integral (f : ℝ → ℝ) :
    sphericalFlux f = (2 * Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, f θ) := by
  simp [sphericalFlux, intervalIntegral.integral_const]

/-- Normalization exactly cancels the outer azimuthal integral. -/
theorem normalizedFlux_eq_integral (f : ℝ → ℝ) :
    normalizedFlux f = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
  rw [normalizedFlux, sphericalFlux_eq_two_pi_mul_integral]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)

/-- `normalizedFlux` is homogeneous in the integrand, with no integrability
hypothesis (the Bochner integral is zero for a nonintegrable function). -/
theorem normalizedFlux_const_mul (c : ℝ) (f : ℝ → ℝ) :
    normalizedFlux (fun θ => c * f θ) = c * normalizedFlux f := by
  rw [normalizedFlux_eq_integral, normalizedFlux_eq_integral,
    intervalIntegral.integral_const_mul]

/-- Scalar multiples of the standard density realize every real normalized
flux while leaving the separately defined transition loop unchanged. -/
theorem normalizedFlux_scaledCurvatureDensity (c : ℝ) :
    normalizedFlux (fun θ => c * curvatureDensity θ) = c := by
  rw [normalizedFlux_const_mul, normalizedFlux_curvatureDensity, mul_one]

/-- The integral of the actual north-minus-south Berry coefficient along the
equator computes the selected spherical flux. -/
theorem sphericalFlux_eq_equatorial_connection_integral :
    sphericalFlux curvatureDensity =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (connectionRaw (northRaw (Real.pi / 2)) φ - connectionRaw (southRaw (Real.pi / 2)) φ) := by
  simp

/-- The same equatorial integral is `2π` times the intrinsic winding number of
the selected angle loop. -/
theorem equatorial_connection_integral_eq_two_pi_mul_winding :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (connectionRaw (northRaw (Real.pi / 2)) φ - connectionRaw (southRaw (Real.pi / 2)) φ)) =
      (2 * Real.pi) *
        (AddCircle.windingNumber (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) : ℝ) := by
  rw [← sphericalFlux_eq_equatorial_connection_integral]
  rw [sphericalFlux_curvatureDensity, GeometricFlux.windingNumber_exponentialLoop]
  norm_num

/-- Fixed-data curvature--winding equality: no general Stokes or quantization
statement is hidden in its hypotheses, because there are none. -/
theorem normalizedFlux_curvatureDensity_eq_winding :
    normalizedFlux curvatureDensity =
      (AddCircle.windingNumber (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) : ℝ) := by
  rw [normalizedFlux_curvatureDensity, GeometricFlux.windingNumber_exponentialLoop]
  norm_num

/-- Arbitrary normalized fluxes and arbitrary integer windings coexist. This
is a sharpness countermodel to reading the fixed equality above as a theorem
about independent densities and loops. -/
theorem independent_flux_and_winding (c : ℝ) {p : ℝ} [Fact (0 < p)] (n : ℤ) :
    normalizedFlux (fun θ => c * curvatureDensity θ) = c ∧
      AddCircle.windingNumber (.of (.mk (AddCircle.zsmulLoop p 0 n))) = n := by
  exact ⟨normalizedFlux_scaledCurvatureDensity c,
    AddCircle.windingNumber_zsmulLoop 0 n⟩

/-- For every real number there is a density with that normalized flux, even
with the winding of the original loop held fixed at one. -/
theorem exists_density_flux_of_same_winding (c : ℝ) :
    ∃ f : ℝ → ℝ, normalizedFlux f = c ∧
      AddCircle.windingNumber (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) = 1 := by
  exact ⟨fun θ => c * curvatureDensity θ, normalizedFlux_scaledCurvatureDensity c,
    GeometricFlux.windingNumber_exponentialLoop⟩

/-- General phase-integral/winding identity. The real function `F` supplies
both the primitive integrated on `[0,p]` and, after rescaling to the unit
interval, a lift of the arbitrary `AddCircle` loop `γ`. -/
theorem phaseIntegral_eq_period_mul_winding {p : ℝ} [Fact (0 < p)]
    (γ : Path (0 : AddCircle p) 0) (F : ℝ → ℝ)
    (hF : Differentiable ℝ F)
    (hint : IntervalIntegrable (deriv F) MeasureTheory.volume 0 p)
    (hLift : ∀ t : unitInterval, (F ((t : ℝ) * p) : AddCircle p) = γ t) :
    (∫ φ in (0 : ℝ)..p, deriv F φ) =
      p * (AddCircle.windingNumber (.of (.mk γ)) : ℝ) := by
  let lift : C(unitInterval, ℝ) :=
    ⟨fun t => F ((t : ℝ) * p),
      hF.continuous.comp (continuous_subtypeVal.mul continuous_const)⟩
  have hLift' : ((↑) : ℝ → AddCircle p) ∘ lift = γ := by
    funext t
    exact hLift t
  have hw := AddCircle.windingNumber_eq_div γ lift hLift'
  have hInt : (∫ φ in (0 : ℝ)..p, deriv F φ) = F p - F 0 := by
    simpa using intervalIntegral.integral_deriv_eq_sub
      (f := F) (a := 0) (b := p) (fun _ _ => hF _) hint
  calc
    (∫ φ in (0 : ℝ)..p, deriv F φ) = F p - F 0 := hInt
    _ = p * ((F p - F 0) / p) := by
      field_simp [ne_of_gt (Fact.out : 0 < p)]
    _ = p * ((lift 1 - lift 0) / p) := by simp [lift]
    _ = p * (AddCircle.windingNumber (.of (.mk γ)) : ℝ) := by rw [← hw]

/-- Variant in which the connection coefficient `a` is explicitly identified
with the derivative of the lifted phase. -/
theorem connectionPhaseIntegral_eq_period_mul_winding {p : ℝ} [Fact (0 < p)]
    (γ : Path (0 : AddCircle p) 0) (a F : ℝ → ℝ)
    (hF : Differentiable ℝ F) (ha : deriv F = a)
    (hint : IntervalIntegrable a MeasureTheory.volume 0 p)
    (hLift : ∀ t : unitInterval, (F ((t : ℝ) * p) : AddCircle p) = γ t) :
    (∫ φ in (0 : ℝ)..p, a φ) =
      p * (AddCircle.windingNumber (.of (.mk γ)) : ℝ) := by
  rw [← ha]
  exact phaseIntegral_eq_period_mul_winding γ F hF (ha.symm ▸ hint) hLift

/-- Sharp conditional correspondence. `hStokes` is exactly the global
curvature/phase-boundary input not proved merely by the selected numerals.
The remaining hypotheses prove the phase integral equals `2π` times the
intrinsic winding of the same loop. -/
theorem normalizedFlux_eq_winding_of_stokes_and_lift
    (density a F : ℝ → ℝ) (γ : Path (0 : AddCircle (2 * Real.pi)) 0)
    (hF : Differentiable ℝ F) (ha : deriv F = a)
    (hint : IntervalIntegrable a MeasureTheory.volume 0 (2 * Real.pi))
    (hLift : ∀ t : unitInterval,
      (F ((t : ℝ) * (2 * Real.pi)) : AddCircle (2 * Real.pi)) = γ t)
    (hStokes : sphericalFlux density = ∫ φ in (0 : ℝ)..(2 * Real.pi), a φ) :
    normalizedFlux density = (AddCircle.windingNumber (.of (.mk γ)) : ℝ) := by
  have hw : (∫ φ in (0 : ℝ)..(2 * Real.pi), a φ) =
      (2 * Real.pi) * (AddCircle.windingNumber (.of (.mk γ)) : ℝ) :=
    connectionPhaseIntegral_eq_period_mul_winding γ a F hF ha hint hLift
  rw [normalizedFlux, hStokes, hw]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)

/-- The general conditional correspondence applies to the selected data with
`F φ = φ`. Its `hStokes` premise is still discharged by the fixed flux and
connection computations, not by a new exterior-derivative theorem. -/
theorem normalizedFlux_curvatureDensity_eq_winding_via_lift :
    normalizedFlux curvatureDensity =
      (AddCircle.windingNumber (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) : ℝ) := by
  let a : ℝ → ℝ := fun φ =>
    connectionRaw (northRaw (Real.pi / 2)) φ - connectionRaw (southRaw (Real.pi / 2)) φ
  have ha : deriv (fun φ : ℝ => φ) = a := by
    funext φ
    simp [a]
  have hint : IntervalIntegrable a MeasureTheory.volume 0 (2 * Real.pi) := by
    have ha1 : a = fun _ => (1 : ℝ) := by
      funext φ
      exact connectionRaw_north_sub_south _ _
    rw [ha1]
    exact intervalIntegrable_const
  have hLift : ∀ t : unitInterval,
      (((t : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) =
        GeometricFlux.exponentialLoop (2 * Real.pi) t := by
    intro t
    change (((t : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) =
      (AddCircle.zsmulLoop (2 * Real.pi) 0 1) t
    rw [AddCircle.zsmulLoop_apply]
    simp
  exact normalizedFlux_eq_winding_of_stokes_and_lift curvatureDensity a (fun φ => φ)
    (GeometricFlux.exponentialLoop (2 * Real.pi)) differentiable_id ha hint hLift
    (by simp [a])

end

end GeometricFlux.CurvatureWindingAudit
