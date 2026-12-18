module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Unit directions in a real inner-product space

This file adds the analytic API for `NormedSpace.normalize` which is needed when a
smooth spatial path is pushed forward to the unit sphere. The algebraic API is
already in `Mathlib.Analysis.Normed.Module.Normalize`.
-/

open Metric Set
open scoped RealInnerProductSpace Topology

@[expose] public section

namespace NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalization is continuous at every nonzero vector. -/
theorem continuousAt_normalize {x : E} (hx : x ≠ 0) :
    ContinuousAt (normalize : E → E) x := by
  unfold normalize
  fun_prop (disch := simp [hx])

/-- Normalization is continuous on the complement of the origin. -/
theorem continuousOn_normalize :
    ContinuousOn (normalize : E → E) {0}ᶜ := by
  intro x hx
  exact (continuousAt_normalize (by simpa using hx)).continuousWithinAt

/-- The nonzero part of a normed space, as a topological subtype. -/
abbrev Nonzero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := ({0}ᶜ : Set E)

/-- The unit direction of a nonzero vector, bundled as a point of the unit sphere. -/
noncomputable def unitDirection (x : Nonzero E) : sphere (0 : E) 1 :=
  ⟨normalize x.1, mem_sphere_zero_iff_norm.mpr
    (norm_normalize (by simpa only [mem_compl_iff, mem_singleton_iff] using x.2))⟩

@[simp]
theorem coe_unitDirection (x : Nonzero E) : (unitDirection x : E) = normalize x.1 := rfl

/-- The bundled unit-direction map is continuous. -/
theorem continuous_unitDirection : Continuous (unitDirection : Nonzero E → sphere (0 : E) 1) :=
  continuous_induced_rng.mpr
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_normalize)

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Normalization is smooth at every nonzero vector of a real inner-product space. -/
theorem contDiffAt_normalize {n : WithTop ℕ∞} {x : F} (hx : x ≠ 0) :
    ContDiffAt ℝ n (normalize : F → F) x := by
  apply ContDiffAt.smul _ contDiffAt_id
  exact (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)

/-- Normalization is differentiable at every nonzero vector. -/
theorem differentiableAt_normalize {x : F} (hx : x ≠ 0) :
    DifferentiableAt ℝ (normalize : F → F) x :=
  (contDiffAt_normalize (n := 1) hx).differentiableAt one_ne_zero

/-- Smooth nonzero paths have smooth unit-direction paths. -/
theorem _root_.ContDiffAt.normalizePath {n : WithTop ℕ∞} {f : ℝ → F} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (h0 : f x ≠ 0) :
    ContDiffAt ℝ n (fun t => normalize (f t)) x :=
  (contDiffAt_normalize h0).comp x hf

/-- Differentiable nonzero paths have differentiable unit-direction paths. -/
theorem _root_.DifferentiableAt.normalizePath {f : ℝ → F} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0) :
    DifferentiableAt ℝ (fun t => normalize (f t)) x :=
  (differentiableAt_normalize h0).comp x hf

/-- The derivative of the norm along a nonzero differentiable path is the inner
product with its unit direction. -/
theorem hasDerivAt_norm {f : ℝ → F} {f' : F} {x : ℝ}
    (hf : HasDerivAt f f' x) (h0 : f x ≠ 0) :
    HasDerivAt (fun t => ‖f t‖) (inner ℝ (normalize (f x)) f') x := by
  have hdiff : DifferentiableAt ℝ (fun t => ‖f t‖) x :=
    hf.differentiableAt.norm ℝ h0
  have h := hdiff.hasDerivAt
  convert h using 1
  have h1 := (h.pow 2).deriv
  have h2 := hf.norm_sq.deriv
  norm_num at h1
  change deriv (fun t => ‖f t‖ ^ 2) x =
    2 * ‖f x‖ * deriv (fun t => ‖f t‖) x at h1
  rw [h2] at h1
  have hr : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hi : inner ℝ (normalize (f x)) f' = ‖f x‖⁻¹ * inner ℝ (f x) f' := by
    simp [normalize, real_inner_smul_left]
  rw [hi]
  field_simp
  nlinarith [h1, h2]

/-- The derivative of the unit direction along a nonzero differentiable path is
the tangential projection of the path derivative, divided by the norm. -/
theorem hasDerivAt_normalize {f : ℝ → F} {f' : F} {x : ℝ}
    (hf : HasDerivAt f f' x) (h0 : f x ≠ 0) :
    HasDerivAt (fun t => normalize (f t))
      (‖f x‖⁻¹ •
        (f' - inner ℝ (normalize (f x)) f' • normalize (f x))) x := by
  have hr : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hraw : HasDerivAt (fun t => normalize (f t))
      (‖f x‖⁻¹ • f' -
        (inner ℝ (normalize (f x)) f' / ‖f x‖ ^ 2) • f x) x := by
    simpa only [Pi.smul_def', Pi.smul_apply, Pi.inv_apply, normalize, sub_eq_add_neg,
      neg_smul, neg_div] using ((hasDerivAt_norm hf h0).inv hr).smul hf
  have hscalar : inner ℝ (normalize (f x)) f' / ‖f x‖ ^ 2 =
      ‖f x‖⁻¹ * (inner ℝ (normalize (f x)) f' * ‖f x‖⁻¹) := by
    simp only [div_eq_mul_inv, pow_two]
    ring
  rw [hscalar] at hraw
  simpa only [normalize, smul_sub, smul_smul] using hraw

/-- The normalized-path derivative simplifies when the path already has unit
norm at the point. -/
theorem hasDerivAt_normalize_of_norm_eq_one {f : ℝ → F} {f' : F} {x : ℝ}
    (hf : HasDerivAt f f' x) (hnorm : ‖f x‖ = 1) :
    HasDerivAt (fun t => normalize (f t))
      (f' - inner ℝ (f x) f' • f x) x := by
  have h0 : f x ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  simpa [hnorm, normalize_eq_self_of_norm_eq_one hnorm] using
    hasDerivAt_normalize hf h0

/-- Explicit `deriv` formula for a normalized differentiable path. -/
theorem deriv_normalize {f : ℝ → F} {f' : F} {x : ℝ}
    (hf : HasDerivAt f f' x) (h0 : f x ≠ 0) :
    deriv (fun t => normalize (f t)) x = ‖f x‖⁻¹ •
      (f' - inner ℝ (normalize (f x)) f' • normalize (f x)) :=
  (hasDerivAt_normalize hf h0).deriv

/-- The derivative of a unit-direction path is tangent to the unit sphere. -/
theorem inner_normalize_deriv {f : ℝ → F} {f' : F} {x : ℝ}
    (hf : HasDerivAt f f' x) (h0 : f x ≠ 0) :
    inner ℝ (normalize (f x)) (deriv (fun t => normalize (f t)) x) = 0 := by
  rw [deriv_normalize hf h0, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_normalize h0]
  norm_num

/-- A differentiable path constrained to the unit sphere has a tangent
derivative. -/
theorem inner_deriv_eq_zero_of_forall_norm_eq_one {f : ℝ → F} {f' : F} {x : ℝ}
    (hf : HasDerivAt f f' x) (hunit : ∀ t, ‖f t‖ = 1) :
    inner ℝ (f x) f' = 0 := by
  have hsq : (fun t => ‖f t‖ ^ 2) = fun _ : ℝ => (1 : ℝ) := by
    funext t
    rw [hunit]
    norm_num
  have hzero : deriv (fun t => ‖f t‖ ^ 2) x = 0 := by
    rw [hsq]
    simp
  rw [hf.norm_sq.deriv] at hzero
  linarith

end InnerProduct

end NormedSpace
