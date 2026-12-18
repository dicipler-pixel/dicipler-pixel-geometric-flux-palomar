module

public import GeometricFlux.BerryGauge
public import GeometricFlux.Winding
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Covering.FundamentalGroupCircle

@[expose] public section

/-!
# The two charts of the Pauli eigenline

This file contains the chart-level part of the Pauli monopole calculation. It uses
`Circle.exp` for phases, `EuclideanSpace` and `Berry.connectionRe` for the canonical
Berry connection, and `AddCircle.windingNumber` for the topological winding statement.
-/

noncomputable section

open Complex
open scoped ComplexConjugate

namespace PauliEigenline

/-- A complex spinor with its canonical Euclidean inner product. -/
abbrev Spinor (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- The clutching phase `exp (φ I)`, represented by Mathlib's circle exponential. -/
def transition (φ : ℝ) : ℂ := Circle.exp φ

/-- Northern-chart lower-eigenvalue spinor. -/
def north (θ φ : ℝ) : Spinor 2 :=
  !₂[-(Real.sin (θ / 2) : ℂ) * (Circle.exp (-φ) : ℂ), Real.cos (θ / 2)]

/-- Southern-chart lower-eigenvalue spinor. -/
def south (θ φ : ℝ) : Spinor 2 :=
  !₂[-(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ) * transition φ]

/-- Squared norm of a finite complex spinor, expressed without a square root. -/
def normSq {ι : Type*} [Fintype ι] (u : ι → ℂ) : ℝ :=
  ∑ j, Complex.normSq (u j)

@[simp] theorem coe_transition (φ : ℝ) :
    transition φ = Complex.exp ((φ : ℂ) * I) := rfl

@[simp] theorem norm_transition (φ : ℝ) : ‖transition φ‖ = 1 := by
  simp

@[simp] theorem normSq_transition (φ : ℝ) : Complex.normSq (transition φ) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_transition, one_pow]

@[simp] theorem transition_zero : transition 0 = 1 := by
  simp [transition]

theorem transition_periodic : Function.Periodic transition (2 * Real.pi) := by
  intro φ
  simp [transition]

@[simp] theorem transition_mul_exp_neg (φ : ℝ) :
    transition φ * (Circle.exp (-φ) : ℂ) = 1 := by
  simp only [transition, Circle.coe_exp, Complex.ofReal_neg]
  rw [← Complex.exp_add]
  simp

theorem hasDerivAt_transition (φ : ℝ) :
    HasDerivAt transition (I * transition φ) φ := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I φ := by
    simpa using (hasDerivAt_id φ).ofReal_comp.mul_const I
  simpa only [coe_transition, mul_comm (Complex.exp _)] using! h.cexp

@[simp] theorem deriv_transition (φ : ℝ) :
    deriv transition φ = I * transition φ :=
  (hasDerivAt_transition φ).deriv

theorem conj_transition (φ : ℝ) :
    conj (transition φ) = (Circle.exp (-φ) : ℂ) := by
  rw [coe_transition, Circle.coe_exp, Complex.ofReal_neg, ← Complex.exp_conj]
  congr 1
  simp

@[simp] theorem conj_transition_mul_transition (φ : ℝ) :
    conj (transition φ) * transition φ = 1 := by
  rw [conj_transition, mul_comm, transition_mul_exp_neg]

@[simp] theorem transition_winding_density (φ : ℝ) :
    (-I * (conj (transition φ) * deriv transition φ)).re = 1 := by
  rw [deriv_transition]
  have h : conj (transition φ) * (I * transition φ) = I := by
    rw [← mul_assoc, mul_comm (conj (transition φ)) I, mul_assoc,
      conj_transition_mul_transition, mul_one]
  rw [h]
  simp

/-- The conventional integral formula for the winding of the clutching phase. -/
theorem transition_winding_integral :
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (-I * (conj (transition φ) * deriv transition φ)).re = 1 := by
  simp_rw [transition_winding_density]
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one, sub_zero]
  field_simp

@[simp] theorem south_eq_transition_north (θ φ : ℝ) :
    south θ φ = transition φ • north θ φ := by
  apply (WithLp.ext_iff 2).mpr
  funext j
  fin_cases j
  · change -(Real.sin (θ / 2) : ℂ) =
      transition φ * (-(Real.sin (θ / 2) : ℂ) * (Circle.exp (-φ) : ℂ))
    rw [show transition φ * (-(Real.sin (θ / 2) : ℂ) * (Circle.exp (-φ) : ℂ)) =
        -(Real.sin (θ / 2) : ℂ) * (transition φ * (Circle.exp (-φ) : ℂ)) by ring,
      transition_mul_exp_neg]
    ring
  · change (Real.cos (θ / 2) : ℂ) * transition φ =
      transition φ * (Real.cos (θ / 2) : ℂ)
    ring

@[simp] theorem normSq_exp_neg (φ : ℝ) :
    Complex.normSq (Circle.exp (-φ) : ℂ) = 1 := by
  exact Circle.normSq_coe _

theorem normSq_north (θ φ : ℝ) : normSq (north θ φ) = 1 := by
  simp only [normSq, Fin.sum_univ_two, north, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, normSq_exp_neg, mul_one]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

theorem normSq_south (θ φ : ℝ) : normSq (south θ φ) = 1 := by
  simp only [normSq, Fin.sum_univ_two, south, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, normSq_transition]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- All component derivatives used in the northern connection calculation. -/
theorem hasDerivAt_north_zero (θ φ : ℝ) :
    HasDerivAt (fun t => north θ t 0)
      ((-(Real.sin (θ / 2)) : ℂ) * (-I * (Circle.exp (-φ) : ℂ))) φ := by
  have h : HasDerivAt (fun t : ℝ => (-t : ℝ) * (I : ℂ)) (-I) φ := by
    convert ((hasDerivAt_id φ).neg.ofReal_comp).mul_const I using 1 <;> simp
  have he := h.cexp
  simp only [neg_mul, Complex.ofReal_neg] at he
  have he' : HasDerivAt (fun t : ℝ => (Circle.exp (-t) : ℂ))
      (-I * (Circle.exp (-φ) : ℂ)) φ := by
    simpa only [Circle.coe_exp, Complex.ofReal_neg, neg_mul,
      mul_comm (Complex.exp _)] using! he
  simpa only [north, Matrix.cons_val_zero] using!
    he'.const_mul (-(Real.sin (θ / 2)) : ℂ)

@[simp] theorem hasDerivAt_north_one (θ φ : ℝ) :
    HasDerivAt (fun t => north θ t 1) 0 φ := by
  simp only [north, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact hasDerivAt_const φ _

/-- The northern section is differentiable as a path in Euclidean spinor space. -/
theorem differentiableAt_north (θ φ : ℝ) : DifferentiableAt ℝ (north θ) φ := by
  rw [differentiableAt_piLp]
  intro j
  fin_cases j
  · exact (hasDerivAt_north_zero θ φ).differentiableAt
  · exact (hasDerivAt_north_one θ φ).differentiableAt

@[simp] theorem deriv_north_zero (θ φ : ℝ) :
    deriv (fun t => north θ t 0) φ =
      (-(Real.sin (θ / 2)) : ℂ) * (-I * (Circle.exp (-φ) : ℂ)) :=
  (hasDerivAt_north_zero θ φ).deriv

@[simp] theorem deriv_north_one (θ φ : ℝ) :
    deriv (fun t => north θ t 1) φ = 0 := by
  exact (hasDerivAt_north_one θ φ).deriv

private theorem berry_north_aux (s : ℝ) (z : ℂ) (hz : conj z * z = 1) :
    (I * (((-(s : ℝ) : ℂ) * (-I * z)) * conj ((-(s : ℝ) : ℂ) * z))).re = s ^ 2 := by
  simp only [map_mul, map_neg, Complex.conj_ofReal]
  calc
    _ = (I * (((s : ℂ) ^ 2 * -I) * (conj z * z))).re := by congr 2; ring
    _ = s ^ 2 := by rw [hz]; simp; norm_cast

/-- Component characterization of the canonical connection on a Euclidean path.
This is the bridge to raw finite spinors without introducing a second connection. -/
theorem connectionRe_toLp_apply {ι : Type*} [Fintype ι]
    (u : ℝ → ι → ℂ) (φ : ℝ)
    (hu : ∀ j, DifferentiableAt ℝ (fun t => u t j) φ) :
    Berry.connectionRe (fun t => WithLp.toLp 2 (u t)) φ =
      (I * ∑ j, conj (u φ j) * deriv (fun t => u t j) φ).re := by
  have hE : DifferentiableAt ℝ (fun t => WithLp.toLp 2 (u t)) φ := by
    rw [differentiableAt_piLp]
    exact hu
  have hderiv (j : ι) :
      (deriv (fun t => WithLp.toLp 2 (u t)) φ) j = deriv (fun t => u t j) φ := by
    have h := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (WithLp.toLp 2 (u φ)) j).comp_hasDerivAt φ
      hE.hasDerivAt
    exact HasDerivAt.unique h (hu j).hasDerivAt
  unfold Berry.connectionRe Berry.connection
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, hderiv]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem connection_north (θ φ : ℝ) :
    Berry.connectionRe (north θ) φ = Real.sin (θ / 2) ^ 2 := by
  have hzero : (deriv (north θ) φ) 0 =
      (-(Real.sin (θ / 2)) : ℂ) * (-I * (Circle.exp (-φ) : ℂ)) := by
    have h := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (north θ φ) 0).comp_hasDerivAt φ
      (differentiableAt_north θ φ).hasDerivAt
    exact HasDerivAt.unique h (hasDerivAt_north_zero θ φ)
  have hone : (deriv (north θ) φ) 1 = 0 := by
    have h := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (north θ φ) 1).comp_hasDerivAt φ
      (differentiableAt_north θ φ).hasDerivAt
    exact HasDerivAt.unique h (hasDerivAt_north_one θ φ)
  unfold Berry.connectionRe Berry.connection
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, hzero, hone, north, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, add_zero]
  exact berry_north_aux _ (Circle.exp (-φ) : ℂ) (by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]
    norm_num)


/-- The north section is normalized in the canonical inner-product sense. -/
theorem isNormalized_north (θ : ℝ) : Berry.IsNormalized (north θ) := by
  intro φ
  have hsq : ‖north θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, normSq] using
      normSq_north θ φ
  nlinarith [norm_nonneg (north θ φ)]

/-- **Gauge transformation by the clutching phase.**  Multiplication by
`exp (φ I)` subtracts one from the canonical real Berry connection. -/
theorem connection_transition_smul {ι : Type*} [Fintype ι]
    (u : ℝ → EuclideanSpace ℂ ι) (φ : ℝ)
    (hu : DifferentiableAt ℝ u φ) (hn : ‖u φ‖ = 1) :
    Berry.connectionRe (fun t => transition t • u t) φ =
      Berry.connectionRe u φ - 1 := by
  have hphase : Berry.phase id = transition := by
    funext t
    simp [Berry.phase, transition, Circle.coe_exp, mul_comm]
  have h := Berry.connectionRe_gauge (E := EuclideanSpace ℂ ι)
    (hasDerivAt_id φ) hu.hasDerivAt hn
  have heq : (fun t => transition t • u t) = transition • u := by
    funext t
    rfl
  rw [heq]
  simpa only [Berry.gauge, hphase] using h

/-- The northern Berry connection in half-angle-independent form. -/
theorem connection_north_half (θ φ : ℝ) :
    Berry.connectionRe (north θ) φ = (1 - Real.cos θ) / 2 := by
  rw [connection_north]
  calc
    Real.sin (θ / 2) ^ 2 = 1 / 2 - Real.cos (2 * (θ / 2)) / 2 :=
      Real.sin_sq_eq_half_sub _
    _ = (1 - Real.cos θ) / 2 := by ring_nf

/-- The southern connection follows from the general phase-gauge identity. -/
theorem connection_south (θ φ : ℝ) :
    Berry.connectionRe (south θ) φ = -Real.cos (θ / 2) ^ 2 := by
  have hu : DifferentiableAt ℝ (north θ) φ := differentiableAt_north θ φ
  have hm : (fun t => transition t • north θ t) = south θ := by
    funext t
    exact (south_eq_transition_north θ t).symm
  have h := connection_transition_smul (north θ) φ hu (isNormalized_north θ φ)
  rw [hm, connection_north] at h
  rw [h]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- The two charts differ by the gauge constant one. -/
theorem connection_north_sub_south (θ φ : ℝ) :
    Berry.connectionRe (north θ) φ - Berry.connectionRe (south θ) φ = 1 := by
  rw [connection_north, connection_south]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- The northern connection differentiates to the spherical Berry-curvature density. -/
theorem hasDerivAt_connection_north (θ : ℝ) :
    HasDerivAt (fun t => Berry.connectionRe (north t) 0) (Real.sin θ / 2) θ := by
  have hfun : (fun t => Berry.connectionRe (north t) 0) = (fun t => (1 - Real.cos t) / 2) := by
    funext t
    exact connection_north_half t 0
  rw [hfun]
  simpa using (((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).div_const 2)

/-- Normalized integral of the gauge jump around an arbitrary fixed latitude. -/
theorem normalized_gauge_integral (θ : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (Berry.connectionRe (north θ) φ - Berry.connectionRe (south θ) φ) = 1 := by
  simp_rw [connection_north_sub_south]
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one, sub_zero]
  field_simp

/-- The winding integral in the `1 / (2π)` normalization used in the physics literature. -/
theorem transition_winding :
    (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (-I * (conj (transition φ) * deriv transition φ)).re = 1 := by
  simpa only [one_div] using transition_winding_integral

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- The clutching loop is the canonical positively oriented exponential loop. -/
theorem windingNumber_transition :
    AddCircle.windingNumber (.of (.mk (GeometricFlux.exponentialLoop (2 * Real.pi)))) = 1 := by
  exact GeometricFlux.windingNumber_exponentialLoop

/-- The canonical angle loop is identified pointwise with the clutching phase. -/
theorem homeomorphCircle_transition (t : unitInterval) :
    (AddCircle.homeomorphCircle'
      (GeometricFlux.exponentialLoop (2 * Real.pi) t) : ℂ) =
      transition ((t : ℝ) * (2 * Real.pi)) := by
  rw [GeometricFlux.coe_homeomorphCircle_exponentialLoop, coe_transition]

end PauliEigenline
