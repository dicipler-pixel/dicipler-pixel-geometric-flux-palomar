module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Gauge covariance of the Berry connection

This file isolates the analytic part of Berry's connection which is independent of
any finite matrix model. A section is a path in a complex inner-product space.
We prove its transformation law under a local `U(1)` gauge transformation and its
covariance under reparametrization of the path.

The complex connection is `I * ⟪u, du⟫`; the usual real Berry connection is its
real part. With our convention, multiplication of the section by `exp (I * χ)`
subtracts `dχ` from the connection.
-/

open scoped ComplexConjugate

namespace Berry

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The unit-modulus scalar associated to a real gauge phase. -/
def phase (χ : ℝ → ℝ) (x : ℝ) : ℂ := Complex.exp (Complex.I * (χ x : ℂ))

/-- Pointwise multiplication of a section by a `U(1)` gauge phase. -/
def gauge (χ : ℝ → ℝ) (u : ℝ → E) : ℝ → E := phase χ • u

/-- The complex Berry connection of a path. -/
def connection (u : ℝ → E) (x : ℝ) : ℂ := Complex.I * inner ℂ (u x) (deriv u x)

/-- The real Berry connection of a path. -/
def connectionRe (u : ℝ → E) (x : ℝ) : ℝ := (connection u x).re

/-- A normalized section has unit norm at every parameter value. -/
def IsNormalized (u : ℝ → E) : Prop := ∀ x, ‖u x‖ = 1

@[simp] theorem norm_phase (χ : ℝ → ℝ) (x : ℝ) : ‖phase χ x‖ = 1 := by
  simp [phase, Complex.norm_exp]

@[simp] theorem conj_phase_mul_phase (χ : ℝ → ℝ) (x : ℝ) :
    conj (phase χ x) * phase χ x = 1 := by
  rw [phase, ← Complex.exp_conj, ← Complex.exp_add]
  simp

/-- The derivative of `exp (I * χ)` along a real parameter. -/
theorem HasDerivAt.phase {χ : ℝ → ℝ} {χ' x : ℝ} (hχ : HasDerivAt χ χ' x) :
    HasDerivAt (phase χ) (phase χ x * (Complex.I * (χ' : ℂ))) x := by
  simpa only [Berry.phase] using! (hχ.ofReal_comp.const_mul Complex.I).cexp

/-- The product rule for a gauged section. -/
theorem HasDerivAt.gauge {χ : ℝ → ℝ} {χ' x : ℝ} {u : ℝ → E} {u' : E}
    (hχ : HasDerivAt χ χ' x) (hu : HasDerivAt u u' x) :
    HasDerivAt (Berry.gauge χ u)
      (Berry.phase χ x • u' + (Berry.phase χ x * (Complex.I * (χ' : ℂ))) • u x) x := by
  simpa only [Berry.gauge] using (HasDerivAt.phase hχ).smul hu

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
@[simp] theorem norm_gauge (χ : ℝ → ℝ) (u : ℝ → E) (x : ℝ) :
    ‖gauge χ u x‖ = ‖u x‖ := by
  change ‖phase χ x • u x‖ = ‖u x‖
  rw [norm_smul, norm_phase, one_mul]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem isNormalized_gauge {χ : ℝ → ℝ} {u : ℝ → E} (hu : IsNormalized u) :
    IsNormalized (gauge χ u) := by
  intro x
  simp [hu x]

omit [IsScalarTower ℝ ℂ E] in
/-- Along a normalized differentiable path, `⟪u, du⟫` is purely imaginary, so the
complex Berry connection is real. -/
theorem connection_im {u : ℝ → E} {x : ℝ} (hu : DifferentiableAt ℝ u x)
    (hun : ∀ y, ‖u y‖ = 1) : (connection u x).im = 0 := by
  have hself (y : ℝ) : inner ℂ (u y) (u y) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hun y]
    norm_num
  have hnorm : (fun y => inner ℂ (u y) (u y)) = fun _ => 1 := funext hself
  have hd := hu.hasDerivAt.inner ℂ hu.hasDerivAt
  have hz : inner ℂ (u x) (deriv u x) + inner ℂ (deriv u x) (u x) = 0 := by
    rw [← hd.deriv, hnorm]
    simp
  have hc : inner ℂ (deriv u x) (u x) = conj (inner ℂ (u x) (deriv u x)) :=
    (inner_conj_symm (deriv u x) (u x)).symm
  rw [hc] at hz
  have hre := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
  simp only [connection, Complex.I_mul_im]
  linarith

omit [IsScalarTower ℝ ℂ E] in
/-- The complex and real connections carry the same information on normalized paths. -/
theorem connection_eq_ofReal {u : ℝ → E} {x : ℝ} (hu : DifferentiableAt ℝ u x)
    (hun : ∀ y, ‖u y‖ = 1) : connection u x = (connectionRe u x : ℂ) := by
  apply Complex.ext
  · simp [connectionRe]
  · simp [connectionRe, connection_im hu hun]

/-- Exact gauge transformation of the complex Berry connection. -/
theorem connection_gauge {χ : ℝ → ℝ} {χ' x : ℝ} {u : ℝ → E} {u' : E}
    (hχ : HasDerivAt χ χ' x) (hu : HasDerivAt u u' x) (hun : ‖u x‖ = 1) :
    connection (gauge χ u) x = connection u x - (χ' : ℂ) := by
  have hself : inner ℂ (u x) (u x) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hun]
    norm_num
  have hpc : phase χ x * (starRingEnd ℂ) (phase χ x) = 1 := by
    rw [mul_comm]
    exact conj_phase_mul_phase χ x
  rw [connection, connection, (HasDerivAt.gauge hχ hu).deriv, hu.deriv]
  change Complex.I * inner ℂ (phase χ x • u x)
    (phase χ x • u' + (phase χ x * (Complex.I * (χ' : ℂ))) • u x) =
      Complex.I * inner ℂ (u x) u' - (χ' : ℂ)
  simp only [inner_add_right, inner_smul_left, inner_smul_right, hself, mul_one]
  calc
    _ = (phase χ x * (starRingEnd ℂ) (phase χ x)) *
        (Complex.I * inner ℂ (u x) u' + Complex.I * (Complex.I * (χ' : ℂ))) := by ring
    _ = _ := by
      rw [hpc, one_mul, ← mul_assoc Complex.I Complex.I (χ' : ℂ), Complex.I_mul_I]
      ring

/-- Exact gauge transformation of the real Berry connection. -/
theorem connectionRe_gauge {χ : ℝ → ℝ} {χ' x : ℝ} {u : ℝ → E} {u' : E}
    (hχ : HasDerivAt χ χ' x) (hu : HasDerivAt u u' x) (hun : ‖u x‖ = 1) :
    connectionRe (gauge χ u) x = connectionRe u x - χ' := by
  rw [connectionRe, connection_gauge hχ hu hun, connectionRe]
  simp

/-- The difference oriented as original connection minus gauged connection. -/
theorem connectionRe_sub_gauge {χ : ℝ → ℝ} {χ' x : ℝ} {u : ℝ → E} {u' : E}
    (hχ : HasDerivAt χ χ' x) (hu : HasDerivAt u u' x) (hun : ‖u x‖ = 1) :
    connectionRe u x - connectionRe (gauge χ u) x = χ' := by
  rw [connectionRe_gauge hχ hu hun]
  ring

/-- Gauge transformation stated with `DifferentiableAt` and Lean's `deriv`. -/
theorem connection_gauge_of_differentiableAt {χ : ℝ → ℝ} {x : ℝ} {u : ℝ → E}
    (hχ : DifferentiableAt ℝ χ x) (hu : DifferentiableAt ℝ u x) (hun : ‖u x‖ = 1) :
    connection (gauge χ u) x = connection u x - ((deriv χ x : ℝ) : ℂ) :=
  connection_gauge hχ.hasDerivAt hu.hasDerivAt hun

/-- Real gauge transformation stated with `DifferentiableAt` and Lean's `deriv`. -/
theorem connectionRe_gauge_of_differentiableAt {χ : ℝ → ℝ} {x : ℝ} {u : ℝ → E}
    (hχ : DifferentiableAt ℝ χ x) (hu : DifferentiableAt ℝ u x) (hun : ‖u x‖ = 1) :
    connectionRe (gauge χ u) x = connectionRe u x - deriv χ x :=
  connectionRe_gauge hχ.hasDerivAt hu.hasDerivAt hun

/-- Reparametrization covariance of the complex Berry connection. -/
theorem connection_comp {u : ℝ → E} {u' : E} {γ : ℝ → ℝ} {γ' x : ℝ}
    (hu : HasDerivAt u u' (γ x)) (hγ : HasDerivAt γ γ' x) :
    connection (u ∘ γ) x = (γ' : ℂ) * connection u (γ x) := by
  rw [connection, connection, (hu.scomp x hγ).deriv, hu.deriv]
  simp only [Function.comp_apply]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  exact mul_left_comm Complex.I (γ' : ℂ) (inner ℂ (u (γ x)) u')

/-- Reparametrization covariance of the real Berry connection. -/
theorem connectionRe_comp {u : ℝ → E} {u' : E} {γ : ℝ → ℝ} {γ' x : ℝ}
    (hu : HasDerivAt u u' (γ x)) (hγ : HasDerivAt γ γ' x) :
    connectionRe (u ∘ γ) x = γ' * connectionRe u (γ x) := by
  rw [connectionRe, connection_comp hu hγ, connectionRe]
  simp

/-! ## Curvature invariance under an exact-form gauge shift

For paths, the formulas above give `A ↦ A - dχ`.  In arbitrary dimension, the
corresponding curvature is Mathlib's exterior derivative.  The following results
are the coordinate-free gauge-invariance statement, with its differentiability
assumptions made explicit. -/

section Exterior

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {r : WithTop ℕ∞}

/-- Adding any constant multiple of an exact one-form does not change curvature. -/
theorem extDeriv_add_exact_smul (c : ℝ)
    {A : X → X [⋀^Fin 1]→L[ℝ] ℝ}
    {η : X → X [⋀^Fin 0]→L[ℝ] ℝ} {x : X}
    (hA : DifferentiableAt ℝ A x) (hdη : DifferentiableAt ℝ (extDeriv η) x)
    (hη : ContDiffAt ℝ r η x) (hr : minSmoothness ℝ 2 ≤ r) :
    extDeriv (A + c • extDeriv η) x = extDeriv A x := by
  rw [extDeriv_add hA (hdη.const_smul c), extDeriv_smul,
    extDeriv_extDeriv_apply hη hr, smul_zero, add_zero]

/-- In the sign convention of `connection_gauge`, gauge transformations leave
exterior curvature unchanged. -/
theorem extDeriv_sub_exact
    {A : X → X [⋀^Fin 1]→L[ℝ] ℝ}
    {η : X → X [⋀^Fin 0]→L[ℝ] ℝ} {x : X}
    (hA : DifferentiableAt ℝ A x) (hdη : DifferentiableAt ℝ (extDeriv η) x)
    (hη : ContDiffAt ℝ r η x) (hr : minSmoothness ℝ 2 ≤ r) :
    extDeriv (A - extDeriv η) x = extDeriv A x := by
  simpa only [sub_eq_add_neg, neg_one_smul] using
    extDeriv_add_exact_smul (-1) hA hdη hη hr

end Exterior

end

end Berry
