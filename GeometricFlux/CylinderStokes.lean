module

public import GeometricFlux.PauliEigenline
public import GeometricFlux.SphericalAnalysis
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

@[expose] public section

open MeasureTheory Set Filter Function
open scoped Topology Interval

namespace GeometricFlux.CylinderStokes

noncomputable section

/-- Coordinate curvature of a connection with only an azimuthal component. -/
def azimuthalCurvature (A : ℝ → ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  deriv (fun t => A t φ) θ

/-- Flux through the rectangle `[a,b] × [0,2π]`, oriented by `dθ ∧ dφ`. -/
def rectangleFlux (a b : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in a..b, F θ φ

/-- FTC in the polar coordinate: no curvature or winding is assumed. -/
theorem rectangleFlux_azimuthalCurvature
    (A : ℝ → ℝ → ℝ) (a b : ℝ)
    (hA : ∀ φ, ContDiffOn ℝ 1 (fun θ => A θ φ) (Set.Icc a b)) (hab : a ≤ b) :
    rectangleFlux a b (azimuthalCurvature A) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (A b φ - A a φ) := by
  unfold rectangleFlux azimuthalCurvature
  apply intervalIntegral.integral_congr
  intro φ _
  exact intervalIntegral.integral_deriv_of_contDiffOn_Icc (hA φ) hab

/-- Two hemispheres with regular azimuthal connections leave only their common
boundary difference. This is the Stokes half of the curvature-winding theorem. -/
theorem sphereFlux_eq_equatorial_integral
    (N S : ℝ → ℝ → ℝ)
    (hN : ∀ φ, ContDiffOn ℝ 1 (fun θ => N θ φ) (Set.Icc 0 (Real.pi / 2)))
    (hS : ∀ φ, ContDiffOn ℝ 1 (fun θ => S θ φ) (Set.Icc (Real.pi / 2) Real.pi))
    (hN0 : ∀ φ, N 0 φ = 0) (hSpi : ∀ φ, S Real.pi φ = 0)
    (hNbdry : IntervalIntegrable (N (Real.pi / 2)) volume 0 (2 * Real.pi))
    (hSbdry : IntervalIntegrable (S (Real.pi / 2)) volume 0 (2 * Real.pi)) :
    rectangleFlux 0 (Real.pi / 2) (azimuthalCurvature N) +
        rectangleFlux (Real.pi / 2) Real.pi (azimuthalCurvature S) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (N (Real.pi / 2) φ - S (Real.pi / 2) φ) := by
  rw [rectangleFlux_azimuthalCurvature N 0 (Real.pi / 2) hN (by positivity),
    rectangleFlux_azimuthalCurvature S (Real.pi / 2) Real.pi hS (by linarith [Real.pi_pos])]
  simp only [hN0, hSpi, sub_zero, zero_sub]
  rw [intervalIntegral.integral_neg, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub hNbdry hSbdry]





open PauliEigenline SphericalGeometry

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- The actual northern Pauli Berry coefficient as a function of both coordinates. -/
def northConnection (θ φ : ℝ) : ℝ := Berry.connectionRe (north θ) φ

/-- The actual southern Pauli Berry coefficient as a function of both coordinates. -/
def southConnection (θ φ : ℝ) : ℝ := Berry.connectionRe (south θ) φ

theorem northConnection_eq (θ φ : ℝ) : northConnection θ φ = (1 - Real.cos θ) / 2 := by
  exact connection_north_half θ φ

theorem southConnection_eq (θ φ : ℝ) : southConnection θ φ = (-1 - Real.cos θ) / 2 := by
  have h := connection_north_sub_south θ φ
  have hn := northConnection_eq θ φ
  change Berry.connectionRe (north θ) φ = _ at hn
  change Berry.connectionRe (south θ) φ = _
  linarith

theorem northConnection_contDiff (φ : ℝ) :
    ContDiff ℝ 1 (fun θ => northConnection θ φ) := by
  simp_rw [northConnection_eq]
  exact (contDiff_const.sub Real.contDiff_cos).div_const 2

theorem southConnection_contDiff (φ : ℝ) :
    ContDiff ℝ 1 (fun θ => southConnection θ φ) := by
  simp_rw [southConnection_eq]
  exact (contDiff_const.sub Real.contDiff_cos).div_const 2

@[simp] theorem northConnection_zero (φ : ℝ) : northConnection 0 φ = 0 := by
  rw [northConnection_eq]
  norm_num

@[simp] theorem southConnection_pi (φ : ℝ) : southConnection Real.pi φ = 0 := by
  rw [southConnection_eq]
  norm_num

theorem azimuthalCurvature_north (θ φ : ℝ) :
    azimuthalCurvature northConnection θ φ = curvatureDensity θ := by
  unfold azimuthalCurvature curvatureDensity
  have hfun : (fun t => northConnection t φ) =
      (fun t => Berry.connectionRe (north t) 0) := by
    funext t
    exact (northConnection_eq t φ).trans (connection_north_half t 0).symm
  rw [hfun]
  exact (hasDerivAt_connection_north θ).deriv

theorem azimuthalCurvature_south (θ φ : ℝ) :
    azimuthalCurvature southConnection θ φ = curvatureDensity θ := by
  unfold azimuthalCurvature curvatureDensity
  simp_rw [southConnection_eq]
  have h := (((hasDerivAt_const θ (-1 : ℝ)).sub (Real.hasDerivAt_cos θ)).div_const 2).deriv
  convert h using 1; ring

/-- The selected north/south data satisfy the general two-hemisphere Stokes identity. -/
theorem pauli_hemisphereFlux_eq_equatorial_integral :
    rectangleFlux 0 (Real.pi / 2) (azimuthalCurvature northConnection) +
        rectangleFlux (Real.pi / 2) Real.pi (azimuthalCurvature southConnection) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (northConnection (Real.pi / 2) φ - southConnection (Real.pi / 2) φ) := by
  apply sphereFlux_eq_equatorial_integral
  · exact fun φ => (northConnection_contDiff φ).contDiffOn
  · exact fun φ => (southConnection_contDiff φ).contDiffOn
  · exact northConnection_zero
  · exact southConnection_pi
  · have hfun : northConnection (Real.pi / 2) =
        fun _ => (1 - Real.cos (Real.pi / 2)) / 2 := by
      funext φ
      exact northConnection_eq _ _
    rw [hfun]
    exact continuous_const.intervalIntegrable _ _
  · have hfun : southConnection (Real.pi / 2) =
        fun _ => (-1 - Real.cos (Real.pi / 2)) / 2 := by
      funext φ
      exact southConnection_eq _ _
    rw [hfun]
    exact continuous_const.intervalIntegrable _ _

/-- Splitting a coordinate flux whose density is independent of azimuth. -/
theorem rectangleFlux_split_of_const (f : ℝ → ℝ) (a b c : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntervalIntegrable f volume a c) :
    rectangleFlux a b (fun θ _ => f θ) + rectangleFlux b c (fun θ _ => f θ) =
      rectangleFlux a c (fun θ _ => f θ) := by
  have hab' : IntervalIntegrable f volume a b := hf.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (hab.trans hbc)]
    exact Set.Icc_subset_Icc_right hbc)
  have hbc' : IntervalIntegrable f volume b c := hf.mono_set (by
    rw [Set.uIcc_of_le hbc, Set.uIcc_of_le (hab.trans hbc)]
    exact Set.Icc_subset_Icc_left hab)
  unfold rectangleFlux
  rw [← intervalIntegral.integral_add intervalIntegrable_const intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro φ _
  exact intervalIntegral.integral_add_adjacent_intervals hab' hbc'

/-- The two general Stokes rectangles really are the selected spherical coordinate flux. -/
theorem pauli_hemisphereFlux_eq_sphericalFlux :
    rectangleFlux 0 (Real.pi / 2) (azimuthalCurvature northConnection) +
        rectangleFlux (Real.pi / 2) Real.pi (azimuthalCurvature southConnection) =
      sphericalFlux curvatureDensity := by
  have hN : azimuthalCurvature northConnection = fun θ _ => curvatureDensity θ := by
    funext θ φ
    exact azimuthalCurvature_north θ φ
  have hS : azimuthalCurvature southConnection = fun θ _ => curvatureDensity θ := by
    funext θ φ
    exact azimuthalCurvature_south θ φ
  rw [hN, hS]
  unfold sphericalFlux
  apply rectangleFlux_split_of_const
  · positivity
  · linarith [Real.pi_pos]
  · exact (by unfold curvatureDensity; fun_prop : Continuous curvatureDensity).intervalIntegrable _ _


/-- Spherical Berry flux is the equatorial integral of the chart jump. -/
theorem sphericalFlux_eq_equatorial_integral :
    sphericalFlux curvatureDensity =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (northConnection (Real.pi / 2) φ - southConnection (Real.pi / 2) φ) := by
  rw [← pauli_hemisphereFlux_eq_sphericalFlux, pauli_hemisphereFlux_eq_equatorial_integral]

/-- The equatorial jump integral is `2π` times the intrinsic transition winding. -/
theorem equatorial_integral_eq_two_pi_mul_windingNumber :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (northConnection (Real.pi / 2) φ - southConnection (Real.pi / 2) φ)) =
      2 * Real.pi * (AddCircle.windingNumber
        (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) : ℝ) := by
  have hjump : ∀ φ, northConnection (Real.pi / 2) φ -
      southConnection (Real.pi / 2) φ = 1 := by
    intro φ
    exact connection_north_sub_south (Real.pi / 2) φ
  simp_rw [hjump]
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one, sub_zero]
  rw [windingNumber_transition]
  norm_num

/-- The fixed Pauli data give a checked curvature-flux/equatorial-jump/winding chain. -/
theorem sphericalFlux_eq_two_pi_mul_windingNumber :
    sphericalFlux curvatureDensity =
      2 * Real.pi * (AddCircle.windingNumber
        (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) : ℝ) := by
  rw [sphericalFlux_eq_equatorial_integral, equatorial_integral_eq_two_pi_mul_windingNumber]

/-- Normalized curvature flux is the intrinsic winding number of the transition. -/
theorem normalizedFlux_eq_windingNumber :
    normalizedFlux curvatureDensity =
      (AddCircle.windingNumber
        (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) : ℝ) := by
  rw [normalizedFlux, sphericalFlux_eq_two_pi_mul_windingNumber]
  field_simp

end
end GeometricFlux.CylinderStokes
