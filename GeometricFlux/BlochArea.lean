module

public import GeometricFlux.Pauli.Core
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section

open Filter Matrix Complex
open scoped Topology ComplexConjugate Matrix

namespace GeometricFlux.BlochArea

noncomputable section

abbrev Vec3 := Fin 3 → ℝ

/-- The area element determined by two tangent vectors in `ℝ³`. -/
def tangentArea (a b : Vec3) : ℝ :=
  Real.sqrt ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2)

/-- The square of a triple product is the determinant of the Gram matrix.
This coordinate-free statement is expanded only for its proof. -/
theorem tripleProduct_sq (n a b : Vec3) :
    (n ⬝ᵥ (a ⨯₃ b)) ^ 2 =
      (n ⬝ᵥ n) * ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2) +
        2 * (n ⬝ᵥ a) * (n ⬝ᵥ b) * (a ⬝ᵥ b) -
        (a ⬝ᵥ a) * (n ⬝ᵥ b) ^ 2 - (b ⬝ᵥ b) * (n ⬝ᵥ a) ^ 2 := by
  simp_rw [cross_apply, vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  ring

/-- On the unit sphere, the squared oriented area equals the tangent Gram
determinant. -/
theorem tripleProduct_sq_of_unit_tangent {n a b : Vec3}
    (hn : n ⬝ᵥ n = 1) (ha : n ⬝ᵥ a = 0) (hb : n ⬝ᵥ b = 0) :
    (n ⬝ᵥ (a ⨯₃ b)) ^ 2 =
      (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
  rw [tripleProduct_sq, hn, ha, hb]
  ring

/-- The tangent Gram determinant is nonnegative. -/
theorem tangentGram_nonneg (a b : Vec3) :
    0 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
  have h := cross_dot_cross a b a b
  rw [dotProduct_comm b a] at h
  rw [pow_two, ← h]
  apply Finset.sum_nonneg
  intro i _
  exact mul_self_nonneg _

/-- For a unit Bloch vector and arbitrary tangent directions, twice the
lower-Pauli curvature has the magnitude of the pulled-back round-sphere area
form. Unlike `spherical_curvature`, this is not tied to a coordinate chart. -/
theorem norm_matrixCurvature_of_unit_tangent {n a b : Vec3}
    (hn : n ⬝ᵥ n = 1) (ha : n ⬝ᵥ a = 0) (hb : n ⬝ᵥ b = 0) :
    ‖I * trace (Pauli.lowerProjector n *
        (Pauli.lowerProjectorDeriv a * Pauli.lowerProjectorDeriv b -
          Pauli.lowerProjectorDeriv b * Pauli.lowerProjectorDeriv a))‖ =
      tangentArea a b / 2 := by
  rw [Pauli.curvature]
  simp only [Complex.norm_real]
  change |(n ⬝ᵥ (a ⨯₃ b)) / 2| = tangentArea a b / 2
  rw [abs_div]
  norm_num
  have hsq : (|n ⬝ᵥ (a ⨯₃ b)|) ^ 2 = (Real.sqrt
      ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2)) ^ 2 := by
    rw [sq_abs, tripleProduct_sq_of_unit_tangent hn ha hb,
      Real.sq_sqrt (tangentGram_nonneg a b)]
  have habs : 0 ≤ |n ⬝ᵥ (a ⨯₃ b)| := abs_nonneg _
  have hsqrt : 0 ≤ Real.sqrt
      ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2) := Real.sqrt_nonneg _
  unfold tangentArea
  nlinarith

/-- The pulled-back Pauli curvature is nondegenerate on each tangent plane:
it vanishes precisely on linearly dependent tangent pairs. -/
theorem matrixCurvature_eq_zero_iff_of_unit_tangent {n a b : Vec3}
    (hn : n ⬝ᵥ n = 1) (ha : n ⬝ᵥ a = 0) (hb : n ⬝ᵥ b = 0) :
    I * trace (Pauli.lowerProjector n *
        (Pauli.lowerProjectorDeriv a * Pauli.lowerProjectorDeriv b -
          Pauli.lowerProjectorDeriv b * Pauli.lowerProjectorDeriv a)) = 0 ↔
      ¬ LinearIndependent ℝ ![a, b] := by
  rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
  rw [Pauli.curvature]
  have hcross : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) =
      (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
    rw [cross_dot_cross, dotProduct_comm b a, pow_two]
  constructor
  · intro h
    have ht : (n ⬝ᵥ (a ⨯₃ b)) / 2 = 0 := by exact_mod_cast h
    have ht0 : n ⬝ᵥ (a ⨯₃ b) = 0 := by linarith
    have hs : (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 = 0 := by
      rw [← tripleProduct_sq_of_unit_tangent hn ha hb, ht0]
      norm_num
    have h0 : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = 0 := hcross.trans hs
    simp only [vec3_dotProduct] at h0
    funext i
    fin_cases i
    · change (a ⨯₃ b) 0 = 0; nlinarith [sq_nonneg ((a ⨯₃ b) 0), sq_nonneg ((a ⨯₃ b) 1), sq_nonneg ((a ⨯₃ b) 2)]
    · change (a ⨯₃ b) 1 = 0; nlinarith [sq_nonneg ((a ⨯₃ b) 0), sq_nonneg ((a ⨯₃ b) 1), sq_nonneg ((a ⨯₃ b) 2)]
    · change (a ⨯₃ b) 2 = 0; nlinarith [sq_nonneg ((a ⨯₃ b) 0), sq_nonneg ((a ⨯₃ b) 1), sq_nonneg ((a ⨯₃ b) 2)]
  · intro h
    rw [h]
    simp

end

end GeometricFlux.BlochArea
