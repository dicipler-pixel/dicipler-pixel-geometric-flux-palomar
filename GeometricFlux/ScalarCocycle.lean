module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Complex.Circle

@[expose] public section

/-!
# Rank-one vector bundles from scalar cocycles

This file packages scalar transition functions as a `VectorBundleCore`. It also
records the inverse transition functions which follow from the cocycle identity.
-/

open Set

namespace VectorBundleCore

variable {𝕜 B ι : Type*} [NontriviallyNormedField 𝕜]

section Construction

variable [TopologicalSpace B]

/-- Construct a rank-one vector-bundle core from scalar coordinate changes. -/
noncomputable def ofScalar
    (baseSet : ι → Set B) (isOpen_baseSet : ∀ i, IsOpen (baseSet i))
    (indexAt : B → ι) (mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x))
    (coordChange : ι → ι → B → 𝕜)
    (coordChange_self : ∀ i, ∀ x ∈ baseSet i, coordChange i i x = 1)
    (continuousOn_coordChange : ∀ i j,
      ContinuousOn (coordChange i j) (baseSet i ∩ baseSet j))
    (coordChange_comp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
      coordChange j k x * coordChange i j x = coordChange i k x) :
    VectorBundleCore 𝕜 B 𝕜 ι where
  baseSet := baseSet
  isOpen_baseSet := isOpen_baseSet
  indexAt := indexAt
  mem_baseSet_at := mem_baseSet_at
  coordChange i j x := ContinuousLinearMap.lsmul 𝕜 𝕜 (coordChange i j x)
  coordChange_self i x hx v := by simp [coordChange_self i x hx]
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.lsmul 𝕜 𝕜).continuous.comp_continuousOn
      (continuousOn_coordChange i j)
  coordChange_comp i j k x hx v := by
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← mul_assoc, coordChange_comp i j k x hx]

@[simp] theorem ofScalar_baseSet
    (baseSet : ι → Set B) (isOpen_baseSet : ∀ i, IsOpen (baseSet i))
    (indexAt : B → ι) (mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x))
    (coordChange : ι → ι → B → 𝕜)
    (coordChange_self : ∀ i, ∀ x ∈ baseSet i, coordChange i i x = 1)
    (continuousOn_coordChange : ∀ i j,
      ContinuousOn (coordChange i j) (baseSet i ∩ baseSet j))
    (coordChange_comp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
      coordChange j k x * coordChange i j x = coordChange i k x) :
    (ofScalar baseSet isOpen_baseSet indexAt mem_baseSet_at coordChange
      coordChange_self continuousOn_coordChange coordChange_comp).baseSet = baseSet := rfl

@[simp] theorem ofScalar_coordChange_apply
    (baseSet : ι → Set B) (isOpen_baseSet : ∀ i, IsOpen (baseSet i))
    (indexAt : B → ι) (mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x))
    (coordChange : ι → ι → B → 𝕜)
    (coordChange_self : ∀ i, ∀ x ∈ baseSet i, coordChange i i x = 1)
    (continuousOn_coordChange : ∀ i j,
      ContinuousOn (coordChange i j) (baseSet i ∩ baseSet j))
    (coordChange_comp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
      coordChange j k x * coordChange i j x = coordChange i k x)
    (i j : ι) (x : B) (v : 𝕜) :
    (ofScalar baseSet isOpen_baseSet indexAt mem_baseSet_at coordChange
      coordChange_self continuousOn_coordChange coordChange_comp).coordChange i j x v =
        coordChange i j x * v := rfl

end Construction

/-- The reverse cocycle identities, valid on a double overlap. -/
theorem mul_left_inverse_of_cocycle
    {baseSet : ι → Set B} {g : ι → ι → B → 𝕜}
    (self : ∀ i, ∀ x ∈ baseSet i, g i i x = 1)
    (comp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
      g j k x * g i j x = g i k x)
    {i j : ι} {x : B} (hx : x ∈ baseSet i ∩ baseSet j) :
    g j i x * g i j x = 1 := by
  rw [comp i j i x ⟨⟨hx.1, hx.2⟩, hx.1⟩, self i x hx.1]

theorem mul_right_inverse_of_cocycle
    {baseSet : ι → Set B} {g : ι → ι → B → 𝕜}
    (self : ∀ i, ∀ x ∈ baseSet i, g i i x = 1)
    (comp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
      g j k x * g i j x = g i k x)
    {i j : ι} {x : B} (hx : x ∈ baseSet i ∩ baseSet j) :
    g i j x * g j i x = 1 := by
  rw [comp j i j x ⟨⟨hx.2, hx.1⟩, hx.2⟩, self j x hx.2]

theorem ne_zero_of_cocycle
    {baseSet : ι → Set B} {g : ι → ι → B → 𝕜}
    (self : ∀ i, ∀ x ∈ baseSet i, g i i x = 1)
    (comp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
      g j k x * g i j x = g i k x)
    {i j : ι} {x : B} (hx : x ∈ baseSet i ∩ baseSet j) :
    g i j x ≠ 0 := by
  intro h
  have hi := mul_left_inverse_of_cocycle self comp hx
  rw [h, mul_zero] at hi
  exact zero_ne_one hi

theorem inv_of_cocycle
    {baseSet : ι → Set B} {g : ι → ι → B → 𝕜}
    (self : ∀ i, ∀ x ∈ baseSet i, g i i x = 1)
    (comp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
      g j k x * g i j x = g i k x)
    {i j : ι} {x : B} (hx : x ∈ baseSet i ∩ baseSet j) :
    (g i j x)⁻¹ = g j i x := by
  exact inv_eq_of_mul_eq_one_right (mul_right_inverse_of_cocycle self comp hx)

end VectorBundleCore

namespace VectorBundleCore

section TwoOpen

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]

/-- The line bundle obtained by clutching two trivial bundles over an open cover.
The `false` chart is defined on `U`, the `true` chart on `V`, and the coordinate
change from the first to the second is `g`. -/
noncomputable def ofTwoOpen
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (g : B → 𝕜) (hg : ContinuousOn g (U ∩ V))
    (hg0 : ∀ x ∈ U ∩ V, g x ≠ 0) : VectorBundleCore 𝕜 B 𝕜 Bool := by
  classical
  let baseSet : Bool → Set B := fun i => cond i V U
  let indexAt : B → Bool := fun x => if x ∈ U then false else true
  let coordChange : Bool → Bool → B → 𝕜 := fun i j x =>
    match i, j with
    | false, false | true, true => 1
    | false, true => g x
    | true, false => (g x)⁻¹
  have hmem : ∀ x, x ∈ baseSet (indexAt x) := by
    intro x
    by_cases hx : x ∈ U
    · simp [baseSet, indexAt, hx]
    · have hxV : x ∈ V := by
        have hx' : x ∈ U ∪ V := by rw [hUV]; exact mem_univ x
        exact hx'.resolve_left hx
      simp [baseSet, indexAt, hx, hxV]
  have hself : ∀ i, ∀ x ∈ baseSet i, coordChange i i x = 1 := by
    intro i x hx
    cases i <;> rfl
  have hcont : ∀ i j, ContinuousOn (coordChange i j) (baseSet i ∩ baseSet j) := by
    intro i j
    cases i <;> cases j
    · exact continuousOn_const
    · simpa [baseSet, coordChange] using hg
    · have hg' := hg.inv₀ hg0
      change ContinuousOn (fun x => (g x)⁻¹) (U ∩ V) at hg'
      simpa [baseSet, coordChange, inter_comm] using hg'
    · exact continuousOn_const
  have hcomp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
      coordChange j k x * coordChange i j x = coordChange i k x := by
    intro i j k x hx
    cases i <;> cases j <;> cases k
    all_goals simp only [baseSet, Bool.cond_false, Bool.cond_true] at hx
    all_goals simp only [coordChange, one_mul, mul_one]
    · rw [inv_mul_cancel₀]
      exact hg0 x hx.1
    · rw [mul_inv_cancel₀]
      exact hg0 x ⟨hx.1.2, hx.1.1⟩
  exact ofScalar baseSet (by cases · <;> assumption) indexAt hmem coordChange
    hself hcont hcomp

variable (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
  (g : B → 𝕜) (hg : ContinuousOn g (U ∩ V))
  (hg0 : ∀ x ∈ U ∩ V, g x ≠ 0)

@[simp] theorem ofTwoOpen_baseSet_false :
    (ofTwoOpen U V hU hV hUV g hg hg0).baseSet false = U := rfl

@[simp] theorem ofTwoOpen_baseSet_true :
    (ofTwoOpen U V hU hV hUV g hg hg0).baseSet true = V := rfl

@[simp] theorem ofTwoOpen_coordChange_false_true (x : B) (v : 𝕜) :
    (ofTwoOpen U V hU hV hUV g hg hg0).coordChange false true x v = g x * v := rfl

@[simp] theorem ofTwoOpen_coordChange_true_false (x : B) (v : 𝕜) :
    (ofTwoOpen U V hU hV hUV g hg hg0).coordChange true false x v = (g x)⁻¹ * v := rfl

@[simp] theorem ofTwoOpen_coordChange_self (i : Bool) (x : B) (v : 𝕜) :
    (ofTwoOpen U V hU hV hUV g hg hg0).coordChange i i x v = v := by
  cases i <;> change (1 : 𝕜) * v = v <;> exact one_mul v

/-- The supplied clutching function is recovered by the coordinate change between
Mathlib's two standard local trivializations of the constructed bundle. -/
theorem ofTwoOpen_localTriv_coordChange {x : B} (hx : x ∈ U ∩ V) (v : 𝕜) :
    ((ofTwoOpen U V hU hV hUV g hg hg0).localTriv false).coordChangeL 𝕜
      ((ofTwoOpen U V hU hV hUV g hg hg0).localTriv true) x v = g x * v := by
  exact (ofTwoOpen U V hU hV hUV g hg hg0).localTriv_coordChange_eq false true hx v

/-- The reverse standard coordinate change is multiplication by the inverse. -/
theorem ofTwoOpen_localTriv_coordChange_symm {x : B} (hx : x ∈ U ∩ V) (v : 𝕜) :
    ((ofTwoOpen U V hU hV hUV g hg hg0).localTriv true).coordChangeL 𝕜
      ((ofTwoOpen U V hU hV hUV g hg hg0).localTriv false) x v = (g x)⁻¹ * v := by
  exact (ofTwoOpen U V hU hV hUV g hg hg0).localTriv_coordChange_eq true false
    ⟨hx.2, hx.1⟩ v

/-- Unit-circle clutching data, without separate nonvanishing or inverse-continuity
hypotheses. -/
noncomputable def ofTwoOpenCircle
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (g : B → Circle) (hg : ContinuousOn g (U ∩ V)) : VectorBundleCore ℂ B ℂ Bool :=
  ofTwoOpen U V hU hV hUV (fun x => (g x : ℂ))
    (continuous_subtypeVal.comp_continuousOn hg) (fun x _ => Circle.coe_ne_zero (g x))

@[simp] theorem ofTwoOpenCircle_coordChange
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (g : B → Circle) (hg : ContinuousOn g (U ∩ V)) (x : B) (v : ℂ) :
    (ofTwoOpenCircle U V hU hV hUV g hg).coordChange false true x v = (g x : ℂ) * v := rfl

@[simp] theorem ofTwoOpenCircle_coordChange_inverse
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (g : B → Circle) (hg : ContinuousOn g (U ∩ V)) (x : B) (v : ℂ) :
    (ofTwoOpenCircle U V hU hV hUV g hg).coordChange true false x v =
      (((g x)⁻¹ : Circle) : ℂ) * v := by
  change (g x : ℂ)⁻¹ * v = _
  rw [Circle.coe_inv]

/-- Unit-circle clutching gives unitary coordinate changes on the model fibre. -/
theorem ofTwoOpenCircle_norm_coordChange
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (g : B → Circle) (hg : ContinuousOn g (U ∩ V)) (x : B) (v : ℂ) :
    ‖(ofTwoOpenCircle U V hU hV hUV g hg).coordChange false true x v‖ = ‖v‖ := by
  rw [ofTwoOpenCircle_coordChange, norm_mul, Circle.norm_coe, one_mul]

end TwoOpen

end VectorBundleCore
