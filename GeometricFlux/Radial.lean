module

public import GeometricFlux.Pauli.Core
public import GeometricFlux.Direction
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.SpecificLimits.Basic

import all Mathlib.Analysis.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Radial extension of the Pauli lower projector

The normalized Pauli projector is a positively invariant function on three-dimensional
Euclidean space.  This file develops the resulting radial calculus, proves the obstructed
extension at the origin, and defines the associated spatial curvature density using actual
Fréchet derivatives of the projector.

## Main statements

* `PosInvariant.fderiv_smul`: directional derivatives of a positively invariant function
  scale by the inverse dilation factor.
* `fderiv_extendedProjector_self`: the radial derivative of the normalized projector is zero.
* `not_continuousAt_extendedProjector_zero`: no value can make the total extension continuous.
* `extendedCurvature_smul_of_pos`: the extended curvature density has homogeneity degree `-2`.

The generic analytic lemmas are independent of Pauli matrices and are candidates for a
calculus API.  Matrix norms are chosen by `Matrix.Norms.Elementwise`; this is only a local
norm choice and does not change the underlying matrix entries or products.
-/

open Matrix WithLp
open scoped Topology Matrix.Norms.Elementwise

@[expose] public section

namespace GeometricFlux

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function invariant under dilation by every positive real scalar. -/
def PosInvariant (f : E → F) : Prop := ∀ ⦃r : ℝ⦄, 0 < r → ∀ x, f (r • x) = f x

namespace PosInvariant

variable {f : E → F} {x a : E} {r : ℝ} {L : E →L[ℝ] F}

/-- Euler's identity, in its degree-zero form, for positive dilations. -/
theorem apply_self_eq_zero (hf : HasFDerivAt f L x) (h : PosInvariant f) : L x = 0 := by
  have heq : (fun t : ℝ => f (t • x)) =ᶠ[𝓝 1] fun _ => (1 : ℝ) • f x := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    simp only [h ht x, one_smul]
  simpa using hf.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_const (1 : ℝ) (1 : ℝ)) heq

/-- Positive invariance propagates differentiability to every positive dilate. -/
theorem differentiableAt_smul (h : PosInvariant f) (hr : 0 < r)
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ f (r • x) := by
  have hg : DifferentiableAt ℝ (fun y : E => r⁻¹ • y) (r • x) :=
    differentiableAt_id.const_smul r⁻¹
  have hbase : r⁻¹ • (r • x) = x := by simp [smul_smul, hr.ne']
  have hc : DifferentiableAt ℝ (fun y => f (r⁻¹ • y)) (r • x) := by
    rw [← hbase] at hf
    exact hf.comp (r • x) hg
  have heq : (fun y => f (r⁻¹ • y)) = f := by
    funext y
    exact h (inv_pos.mpr hr) y
  rwa [heq] at hc

/-- The derivative of a positively invariant function scales by `r⁻¹`. -/
theorem fderiv_smul (h : PosInvariant f) (hr : 0 < r)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f (r • x) a = r⁻¹ • fderiv ℝ f x a := by
  have hfs : DifferentiableAt ℝ f (r • x) := h.differentiableAt_smul hr hf
  have hg : HasFDerivAt (fun y : E => r • y) (r • ContinuousLinearMap.id ℝ E) x := by
    convert (hasFDerivAt_id x).const_smul r using 1
    · funext y
      rfl
    · infer_instance
  have hc : HasFDerivAt (fun y => f (r • y))
      ((fderiv ℝ f (r • x)).comp (r • ContinuousLinearMap.id ℝ E)) x := by
    exact hfs.hasFDerivAt.comp x hg
  have heq : (fun y => f (r • y)) = f := by
    funext y
    exact h hr y
  rw [heq] at hc
  have hL := hc.unique hf.hasFDerivAt
  have hv := congrArg (fun M : E →L[ℝ] F => M (r⁻¹ • a)) hL
  simpa [smul_smul, hr.ne'] using hv

end PosInvariant

/-- Real three-dimensional Euclidean space. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- The projector on the ray through `n`, with the conventional value `1 / 2` at the origin.
The latter is only a convention: `not_continuousAt_extendedProjector_zero` shows that this total
function cannot be continuous there. -/
noncomputable def extendedProjector (n : Vec3) : Matrix (Fin 2) (Fin 2) ℂ :=
  Pauli.lowerProjector (ofLp (NormedSpace.normalize n))

theorem differentiableAt_extendedProjector (n : Vec3) (hn : n ≠ 0) :
    DifferentiableAt ℝ extendedProjector n := by
  have hnormalized : DifferentiableAt ℝ NormedSpace.normalize n :=
    NormedSpace.differentiableAt_normalize hn
  have hentry (i : Fin 3) : DifferentiableAt ℝ (fun y : Vec3 => (NormedSpace.normalize y) i) n :=
    (differentiableAt_piLp 2).mp hnormalized i
  have hentryC (i : Fin 3) :
      DifferentiableAt ℝ (fun y : Vec3 => ((NormedSpace.normalize y i : ℝ) : ℂ)) n :=
    Complex.ofRealCLM.differentiableAt.comp n (hentry i)
  apply differentiableAt_pi.mpr
  intro i
  apply differentiableAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [extendedProjector, Pauli.lowerProjector, Pauli.sigma] <;>
    fun_prop

@[simp] theorem extendedProjector_zero : extendedProjector 0 = (2 : ℂ)⁻¹ • 1 := by
  simp [extendedProjector, Pauli.lowerProjector]

theorem lowerProjector_neg (n : Vec3) :
    Pauli.lowerProjector (-ofLp n) = 1 - Pauli.lowerProjector (ofLp n) := by
  simp only [Pauli.lowerProjector, Pauli.sigma_neg, sub_neg_eq_add, eq_sub_iff_add_eq]
  rw [← smul_add]
  have hsum : (1 + Pauli.sigma (ofLp n)) + (1 - Pauli.sigma (ofLp n)) =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by module
  rw [hsum, smul_smul]
  norm_num

theorem extendedProjector_smul_of_pos {r : ℝ} (hr : 0 < r) (n : Vec3) :
    extendedProjector (r • n) = extendedProjector n := by
  simp [extendedProjector, NormedSpace.normalize_smul_of_pos hr]

theorem extendedProjector_smul_of_neg {r : ℝ} (hr : r < 0) (n : Vec3) :
    extendedProjector (r • n) = 1 - extendedProjector n := by
  simp [extendedProjector, NormedSpace.normalize_smul_of_neg hr, lowerProjector_neg]

/-- The positively oriented third Euclidean basis vector. -/
noncomputable def zAxis : Vec3 := EuclideanSpace.single 2 1

@[simp] theorem norm_zAxis : ‖zAxis‖ = 1 := by simp [zAxis]
@[simp] theorem normalize_zAxis : NormedSpace.normalize zAxis = zAxis := by
  exact NormedSpace.normalize_eq_self_of_norm_eq_one norm_zAxis

theorem zAxis_ne_zero : zAxis ≠ 0 := by
  intro h
  have hnorm := norm_zAxis
  rw [h, norm_zero] at hnorm
  norm_num at hnorm

@[simp] theorem extendedProjector_zAxis_zero_zero : extendedProjector zAxis 0 0 = 0 := by
  change Pauli.lowerProjector (ofLp (NormedSpace.normalize zAxis)) 0 0 = 0
  rw [normalize_zAxis]
  simp [Pauli.lowerProjector, Pauli.sigma, zAxis, EuclideanSpace.single]

open Filter Topology

/-- A real coordinate with different one-sided constant values cannot be continuous at zero. -/
theorem not_continuousAt_of_right_eq_zero_left_eq_one (f : ℝ → ℝ)
    (hp : ∀ t, 0 < t → f t = 0) (hn : ∀ t, t < 0 → f t = 1) :
    ¬ ContinuousAt f 0 := by
  intro hf
  have hz := hf.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : (fun n : ℕ => f (1 / ((n : ℝ) + 1))) = (fun _ => 0) := by
    funext n
    exact hp _ (by positivity)
  simp only [Function.comp_def] at hz
  rw [hpos] at hz
  have eq0 : f 0 = 0 := tendsto_nhds_unique hz tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h' := h.neg
    simp only [neg_zero] at h'
    exact h'
  have ho := hf.tendsto.comp hlim
  have hneg : (fun n : ℕ => f (-(1 / ((n : ℝ) + 1)))) = (fun _ => 1) := by
    funext n
    apply hn
    have hh : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  simp only [Function.comp_def] at ho
  rw [hneg] at ho
  have eq1 : f 0 = 1 := tendsto_nhds_unique ho tendsto_const_nhds
  linarith

/-- There is no continuous matrix-valued extension of the normalized projector to the origin. -/
theorem no_continuous_extendedProjector_extension :
    ¬ ∃ F : Vec3 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ n, n ≠ 0 → F n = extendedProjector n) ∧ ContinuousAt F 0 := by
  rintro ⟨F, hF, h⟩
  have hpath : ContinuousAt (fun t : ℝ => t • zAxis) 0 := by fun_prop
  have hcomp : ContinuousAt (fun t : ℝ => F (t • zAxis)) 0 := by
    have h0 : ContinuousAt F ((0 : ℝ) • zAxis) := by simpa using h
    have hcomp0 : ContinuousAt (F ∘ fun t : ℝ => t • zAxis) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => t • zAxis) h0 hpath
    simpa only [Function.comp_def] using hcomp0
  have hentry : ContinuousAt (fun t : ℝ => (F (t • zAxis) 0 0).re) 0 := by
    exact Complex.continuous_re.continuousAt.comp
      ((continuous_apply 0).continuousAt.comp ((continuous_apply 0).continuousAt.comp hcomp))
  apply not_continuousAt_of_right_eq_zero_left_eq_one
    (fun t : ℝ => (F (t • zAxis) 0 0).re) ?_ ?_ hentry
  · intro t ht
    rw [hF _ (smul_ne_zero (ne_of_gt ht) zAxis_ne_zero),
      extendedProjector_smul_of_pos ht, extendedProjector_zAxis_zero_zero]
    rfl
  · intro t ht
    rw [hF _ (smul_ne_zero (ne_of_lt ht) zAxis_ne_zero), extendedProjector_smul_of_neg ht]
    simp

/-- The total normalized projector has no continuous value at the origin. -/
theorem not_continuousAt_extendedProjector_zero : ¬ ContinuousAt extendedProjector 0 := by
  intro h
  exact no_continuous_extendedProjector_extension
    ⟨extendedProjector, fun _ _ => rfl, h⟩

/-- The matrix expression appearing in projector Berry curvature. -/
noncomputable def matrixCurvature {m : Type*} [Fintype m]
    (P D E : Matrix m m ℂ) : ℂ :=
  Complex.I * Matrix.trace (P * (D * E - E * D))

theorem matrixCurvature_smul {m : Type*} [Fintype m]
    (P D E : Matrix m m ℂ) (r : ℝ) :
    matrixCurvature P (r • D) (r • E) = (r ^ 2 : ℝ) • matrixCurvature P D E := by
  have hDE : (r • D) * (r • E) = (r ^ 2 : ℝ) • (D * E) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  have hED : (r • E) * (r • D) = (r ^ 2 : ℝ) • (E * D) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  unfold matrixCurvature
  rw [hDE, hED, ← smul_sub, Matrix.mul_smul, Matrix.trace_smul]
  simp only [Complex.real_smul, Complex.ofReal_pow]
  ring

/-- Positive dilation invariance of the normalized Pauli extension. -/
theorem posInvariant_extendedProjector : PosInvariant extendedProjector := by
  intro r hr n
  exact extendedProjector_smul_of_pos hr n

@[simp] theorem extendedProjector_of_norm_eq_one {n : Vec3} (hn : ‖n‖ = 1) :
    extendedProjector n = Pauli.lowerProjector (ofLp n) := by
  simp [extendedProjector, NormedSpace.normalize_eq_self_of_norm_eq_one hn]

/-- Euler's identity for the normalized projector: its radial derivative vanishes. -/
theorem fderiv_extendedProjector_self {n : Vec3} (hn : n ≠ 0) :
    fderiv ℝ extendedProjector n n = 0 := by
  exact posInvariant_extendedProjector.apply_self_eq_zero
    (differentiableAt_extendedProjector n hn).hasFDerivAt

/-- Directional derivatives of the radial extension scale by the inverse radius. -/
theorem fderiv_extendedProjector_smul {n a : Vec3} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    fderiv ℝ extendedProjector (r • n) a = r⁻¹ • fderiv ℝ extendedProjector n a := by
  exact posInvariant_extendedProjector.fderiv_smul hr (differentiableAt_extendedProjector n hn)

/-- In particular, differentiability at a point propagates along its whole positive ray. -/
theorem differentiableAt_extendedProjector_smul {n : Vec3} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 < r) : DifferentiableAt ℝ extendedProjector (r • n) := by
  exact posInvariant_extendedProjector.differentiableAt_smul hr
    (differentiableAt_extendedProjector n hn)

/-- The total value chosen at the origin cannot be differentiable either. -/
theorem not_differentiableAt_extendedProjector_zero :
    ¬ DifferentiableAt ℝ extendedProjector 0 := by
  exact fun h => not_continuousAt_extendedProjector_zero h.continuousAt

/-- The curvature density of the total normalized projector, assembled from actual
Fréchet derivatives of the matrix-valued map in the two supplied directions. -/
noncomputable def extendedCurvature (n a b : Vec3) : ℂ :=
  matrixCurvature (extendedProjector n)
    (fderiv ℝ extendedProjector n a) (fderiv ℝ extendedProjector n b)

/-- At the undefined direction the Fréchet-derivative convention makes the density zero. -/
@[simp] theorem extendedCurvature_zero (a b : Vec3) : extendedCurvature 0 a b = 0 := by
  simp [extendedCurvature, matrixCurvature,
    fderiv_zero_of_not_differentiableAt not_differentiableAt_extendedProjector_zero]

/-- The spatial curvature density is homogeneous of degree `-2`: dilating the point by a
positive radius scales both directional derivatives by the inverse radius. -/
theorem extendedCurvature_smul_of_pos {n a b : Vec3} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    extendedCurvature (r • n) a b = (r ^ 2 : ℝ)⁻¹ • extendedCurvature n a b := by
  unfold extendedCurvature
  rw [extendedProjector_smul_of_pos hr,
    fderiv_extendedProjector_smul hn hr, fderiv_extendedProjector_smul hn hr,
    matrixCurvature_smul, inv_pow]

end GeometricFlux
