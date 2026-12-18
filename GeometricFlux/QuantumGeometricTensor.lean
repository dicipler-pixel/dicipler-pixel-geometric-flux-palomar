module

public import GeometricFlux.Idempotent
public import GeometricFlux.SphericalCurvature
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Intrinsic Quantum Geometric Tensor on Orthogonal Projectors

Coordinate-free geometry of the intrinsic quantum geometric tensor
`Q_P(V, W) = Tr(P V W)` on orthogonal (Hermitian idempotent) projectors
`P : Matrix n n ℂ` in arbitrary finite dimension, adapted from
`iqgt-core-lean` under the MIT licence:

* `qgt_curvature_sq_le`: the Gram / Bogomolny bound
  `Ω(V, W)² ≤ 4 (g(V, V) g(W, W) - g(V, W)²)` in arbitrary finite dimension;
* `qgt_rigidity`: vanishing metric `g(V, V) = 0` forces `Ω(V, W) = 0`;
* `qgt_unitary_conj`: unitary frame invariance of `Q`, `g`, and `Ω`;
* `qgt_rankOne_fin2_saturation`: exact conformal saturation
  `4 (g(V, V) g(W, W) - g(V, W)²) = Ω(V, W)²` for every rank-1 orthogonal
  projector in `ℂ²` and every pair of Hermitian tangents (coordinate-free);
* `qgt_strict_pos_dim_three`: strict positivity `Ω² < 4 det g` for a rank-1
  orthogonal projector in `ℂ³`; with `qgt_rankOne_fin2_saturation` (the `ℂ²`
  case saturates) and the elementary `Fin 1` case (where `trace P = 1` and
  tangency force `V = W = 0`), `d = 3` is the first dimension admitting a
  positive QGT determinant residual on rank-1 projectors;
* `pauli_spherical_qgt_saturation`: specialization to the spherical Pauli
  projector connecting `qgt` directly to `curvatureDensity θ = sin θ / 2`.
-/

@[expose] public section

namespace GeometricFlux.QuantumGeometricTensor

open Matrix ComplexConjugate WithLp
open scoped ComplexOrder Matrix

section General

variable {n : Type*} [Fintype n]

/-- The intrinsic quantum geometric tensor `Q_P(V, W) = Tr(P V W)`. -/
def qgt (P V W : Matrix n n ℂ) : ℂ := Matrix.trace (P * V * W)

/-- The quantum metric `g_P(V, W) = Re Q_P(V, W)`. -/
noncomputable def qgtMetric (P V W : Matrix n n ℂ) : ℝ := (qgt P V W).re

/-- The signed curvature coordinate `Ω_P(V, W) = 2 Im Q_P(V, W)`.
For an orthogonal projector and Hermitian `V, W`, this is minus the matrix Berry
curvature `i Tr(P[V,W])`. -/
noncomputable def qgtCurvature (P V W : Matrix n n ℂ) : ℝ := 2 * (qgt P V W).im

lemma conjTranspose_eq_of_isStarProjection {P : Matrix n n ℂ} (hP : IsStarProjection P) :
    Pᴴ = P := by
  have h := hP.isSelfAdjoint
  rwa [IsSelfAdjoint, star_eq_conjTranspose] at h

/-- Any tangent `P V + V P = V` at an idempotent `P² = P` is purely off-diagonal:
`P V P = 0`. -/
lemma proj_mul_tangent_mul_proj {P V : Matrix n n ℂ}
    (hId : P * P = P) (hT : P * V + V * P = V) : P * V * P = 0 := by
  have h1 : P * (P * V + V * P) * P = P * V * P := by rw [hT]
  have h2 : P * (V * P) + P * (V * P) = P * (V * P) := by
    calc P * (V * P) + P * (V * P)
        = (P * P) * V * P + P * V * (P * P) := by simp only [hId, Matrix.mul_assoc]
      _ = P * (P * V + V * P) * P := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = P * (V * P) := by rw [h1, Matrix.mul_assoc]
  have h3 : P * (V * P) = 0 := by
    have := add_left_cancel (a := P * (V * P)) (b := P * (V * P)) (c := 0)
      (by simpa [add_zero] using h2)
    exact this
  simpa [Matrix.mul_assoc] using h3

/-- On an idempotent tangent `P V + V P = V`, the complement projection `1 - P`
drops out: `Tr(P V (1 - P) W) = Tr(P V W)`. -/
theorem qgt_eq_projected_complement [DecidableEq n] {P V : Matrix n n ℂ}
    (hId : P * P = P) (hT : P * V + V * P = V) (W : Matrix n n ℂ) :
    Matrix.trace (P * V * (1 - P) * W) = qgt P V W := by
  have hPVP : P * V * P = 0 := proj_mul_tangent_mul_proj hId hT
  unfold qgt
  have h : P * V * (1 - P) * W = P * V * W - (P * V * P) * W := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [h, hPVP, Matrix.zero_mul, sub_zero]

/-- `Q_P(V, W) = Tr((V P)ᴴ (W P))` for Hermitian `V` and an orthogonal projector `P`. -/
theorem qgt_eq_frobenius {P V : Matrix n n ℂ} (hP : IsStarProjection P) (hV : Vᴴ = V)
    (W : Matrix n n ℂ) : qgt P V W = Matrix.trace ((V * P)ᴴ * (W * P)) := by
  unfold qgt
  rw [conjTranspose_mul, hV, conjTranspose_eq_of_isStarProjection hP, ← Matrix.mul_assoc,
    trace_mul_comm (P * V * W) P, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.isIdempotentElem.eq]

/-- The Frobenius pairing is Hermitian: `Tr(Bᴴ A) = conj Tr(Aᴴ B)`. -/
theorem frob_herm (A B : Matrix n n ℂ) :
    Matrix.trace (Bᴴ * A) = conj (Matrix.trace (Aᴴ * B)) := by
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

/-- Hermitian symmetry: `Q_P(W, V) = conj Q_P(V, W)`. -/
theorem qgt_swap {P V W : Matrix n n ℂ} (hP : IsStarProjection P) (hV : Vᴴ = V) (hW : Wᴴ = W) :
    qgt P W V = conj (qgt P V W) := by
  rw [qgt_eq_frobenius hP hW, qgt_eq_frobenius hP hV, frob_herm]

theorem qgtMetric_symm {P V W : Matrix n n ℂ} (hP : IsStarProjection P)
    (hV : Vᴴ = V) (hW : Wᴴ = W) :
    qgtMetric P W V = qgtMetric P V W := by
  unfold qgtMetric
  rw [qgt_swap hP hV hW, Complex.conj_re]

theorem qgtCurvature_antisymm {P V W : Matrix n n ℂ} (hP : IsStarProjection P)
    (hV : Vᴴ = V) (hW : Wᴴ = W) :
    qgtCurvature P W V = -qgtCurvature P V W := by
  unfold qgtCurvature
  rw [qgt_swap hP hV hW, Complex.conj_im]
  ring

theorem qgt_self_im {P V : Matrix n n ℂ} (hP : IsStarProjection P) (hV : Vᴴ = V) :
    (qgt P V V).im = 0 := by
  have h := qgt_swap hP hV hV
  exact Complex.conj_eq_iff_im.mp h.symm

theorem qgt_self_nonneg {P V : Matrix n n ℂ} (hP : IsStarProjection P) (hV : Vᴴ = V) :
    0 ≤ qgt P V V := by
  rw [qgt_eq_frobenius hP hV]
  exact (posSemidef_conjTranspose_mul_self (V * P)).trace_nonneg

theorem qgtMetric_self_nonneg {P V : Matrix n n ℂ} (hP : IsStarProjection P) (hV : Vᴴ = V) :
    0 ≤ qgtMetric P V V :=
  (Complex.nonneg_iff.mp (qgt_self_nonneg hP hV)).1

/-- `Q_P(V, W) - Q_P(W, V) = Tr(P [V, W])`. -/
theorem qgt_sub_qgt_swap (P V W : Matrix n n ℂ) :
    qgt P V W - qgt P W V = Matrix.trace (P * (V * W - W * V)) := by
  unfold qgt
  rw [Matrix.mul_sub, trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Direct bridge to the matrix Berry curvature `i Tr(P [V, W])`. -/
theorem matrixCurvature_eq_neg_qgtCurvature {P V W : Matrix n n ℂ}
    (hP : IsStarProjection P) (hV : Vᴴ = V) (hW : Wᴴ = W) :
    Complex.I * Matrix.trace (P * (V * W - W * V)) = (-(qgtCurvature P V W) : ℂ) := by
  rw [← qgt_sub_qgt_swap, qgt_swap hP hV hW]
  unfold qgtCurvature
  apply Complex.ext
  · simp; ring
  · simp

/-! ### Gram inequality and rigidity in arbitrary finite dimension -/

/-- Two matrices arranged as the two columns of a matrix indexed by `n × n`. -/
def cols (A B : Matrix n n ℂ) : Matrix (n × n) (Fin 2) ℂ :=
  Matrix.of fun p a => ![A, B] a p.1 p.2

theorem frob_sum (A B : Matrix n n ℂ) :
    ∑ p : n × n, conj (A p.1 p.2) * B p.1 p.2 = Matrix.trace (Aᴴ * B) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Complex.star_def]
  exact Finset.sum_comm

theorem gram_entries (A B : Matrix n n ℂ) :
    ((cols A B)ᴴ * cols A B) 0 0 = Matrix.trace (Aᴴ * A) ∧
      ((cols A B)ᴴ * cols A B) 0 1 = Matrix.trace (Aᴴ * B) ∧
      ((cols A B)ᴴ * cols A B) 1 0 = Matrix.trace (Bᴴ * A) ∧
      ((cols A B)ᴴ * cols A B) 1 1 = Matrix.trace (Bᴴ * B) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cols, Matrix.of_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [frob_sum]

/-- The 2×2 Frobenius Gram determinant of two matrices is nonnegative. -/
theorem gram_det_nonneg (A B : Matrix n n ℂ) :
    0 ≤ Matrix.trace (Aᴴ * A) * Matrix.trace (Bᴴ * B) -
      Matrix.trace (Aᴴ * B) * Matrix.trace (Bᴴ * A) := by
  have h := (posSemidef_conjTranspose_mul_self (cols A B)).det_nonneg
  rw [det_fin_two] at h
  obtain ⟨h00, h01, h10, h11⟩ := gram_entries A B
  rwa [h00, h01, h10, h11] at h

/-- Metric control of curvature (Gram inequality):
`(Im Q_P(V, W))² ≤ g_P(V, V) g_P(W, W) - g_P(V, W)²`. -/
theorem qgt_metric_control {P V W : Matrix n n ℂ}
    (hP : IsStarProjection P) (hV : Vᴴ = V) (hW : Wᴴ = W) :
    (qgt P V W).im ^ 2 ≤ qgtMetric P V V * qgtMetric P W W - qgtMetric P V W ^ 2 := by
  set A := V * P
  set B := W * P
  have eVV : qgt P V V = Matrix.trace (Aᴴ * A) := qgt_eq_frobenius hP hV V
  have eWW : qgt P W W = Matrix.trace (Bᴴ * B) := qgt_eq_frobenius hP hW W
  have eVW : qgt P V W = Matrix.trace (Aᴴ * B) := qgt_eq_frobenius hP hV W
  have hBA : Matrix.trace (Bᴴ * A) = conj (Matrix.trace (Aᴴ * B)) := frob_herm A B
  have hAA : (Matrix.trace (Aᴴ * A)).im = 0 := by rw [← eVV]; exact qgt_self_im hP hV
  have hBB : (Matrix.trace (Bᴴ * B)).im = 0 := by rw [← eWW]; exact qgt_self_im hP hW
  have hd := gram_det_nonneg A B
  rw [hBA] at hd
  have hre := (Complex.nonneg_iff.mp hd).1
  unfold qgtMetric
  rw [eVV, eWW, eVW]
  simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, hAA, hBB,
    mul_zero, sub_zero] at hre
  nlinarith [hre]

/-- Coordinate-free QGT determinant / Bogomolny bound in arbitrary finite dimension:
`Ω_P(V, W)² ≤ 4 (g_P(V, V) g_P(W, W) - g_P(V, W)²)`. -/
theorem qgt_curvature_sq_le {P V W : Matrix n n ℂ}
    (hP : IsStarProjection P) (hV : Vᴴ = V) (hW : Wᴴ = W) :
    qgtCurvature P V W ^ 2 ≤ 4 * (qgtMetric P V V * qgtMetric P W W - qgtMetric P V W ^ 2) := by
  have h := qgt_metric_control hP hV hW
  unfold qgtCurvature
  nlinarith [h]

/-- Rigidity: vanishing quantum metric `g_P(V, V) = 0` forces vanishing curvature `Ω_P(V, W) = 0`. -/
theorem qgt_rigidity {P V W : Matrix n n ℂ}
    (hP : IsStarProjection P) (hV : Vᴴ = V) (hW : Wᴴ = W)
    (h0 : qgtMetric P V V = 0) :
    qgtCurvature P V W = 0 := by
  have h := qgt_metric_control hP hV hW
  rw [h0, zero_mul, zero_sub] at h
  have him : (qgt P V W).im = 0 := by
    nlinarith [sq_nonneg (qgtMetric P V W), sq_nonneg (qgt P V W).im]
  unfold qgtCurvature
  rw [him, mul_zero]

/-! ### Unitary / gauge frame invariance -/

/-- Unitary conjugation leaves the intrinsic QGT strictly invariant. -/
theorem qgt_unitary_conj [DecidableEq n] {U : Matrix n n ℂ} (hU : Uᴴ * U = 1)
    (P V W : Matrix n n ℂ) :
    qgt (U * P * Uᴴ) (U * V * Uᴴ) (U * W * Uᴴ) = qgt P V W := by
  unfold qgt
  have e : U * P * Uᴴ * (U * V * Uᴴ) * (U * W * Uᴴ) =
      U * (P * (Uᴴ * U) * V * (Uᴴ * U) * W) * Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [e, hU, Matrix.mul_one, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, hU,
    Matrix.one_mul]

/-- Unitary conjugation leaves the quantum metric invariant. -/
theorem qgtMetric_unitary_conj [DecidableEq n] {U : Matrix n n ℂ} (hU : Uᴴ * U = 1)
    (P V W : Matrix n n ℂ) :
    qgtMetric (U * P * Uᴴ) (U * V * Uᴴ) (U * W * Uᴴ) = qgtMetric P V W := by
  unfold qgtMetric
  rw [qgt_unitary_conj hU]

/-- Unitary conjugation leaves the signed curvature coordinate invariant. -/
theorem qgtCurvature_unitary_conj [DecidableEq n] {U : Matrix n n ℂ} (hU : Uᴴ * U = 1)
    (P V W : Matrix n n ℂ) :
    qgtCurvature (U * P * Uᴴ) (U * V * Uᴴ) (U * W * Uᴴ) = qgtCurvature P V W := by
  unfold qgtCurvature
  rw [qgt_unitary_conj hU]

end General

/-! ### Coordinate-free rank-1 `ℂ²` saturation -/

section RankOneDimTwo

/-- Compression identity for any 2×2 idempotent of trace 1:
`P M P = Tr(P M) • P` for every `M : Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem rankOne_fin2_compress {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hId : P * P = P) (hTr : Matrix.trace P = 1) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    P * M * P = Matrix.trace (P * M) • P := by
  have h00 : P 0 0 * P 0 0 + P 0 1 * P 1 0 = P 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hId 0) 0
  have htr : P 0 0 + P 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hTr
  have hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 0 := by
    linear_combination P 0 0 * htr - h00
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.trace, Matrix.diag, Fin.sum_univ_two, smul_eq_mul]
  · linear_combination -M 1 1 * hdet
  · linear_combination M 0 1 * hdet
  · linear_combination M 1 0 * hdet
  · linear_combination -M 0 0 * hdet

/-- Coordinate-free exact conformal saturation in `ℂ²`: for every rank-1 orthogonal
projector `P` in `ℂ²` (`IsStarProjection P`, `trace P = 1`) and every pair of
Hermitian tangents `V, W`, `4 (g_VV g_WW - g_VW²) = Ω_VW²` identically. -/
theorem qgt_rankOne_fin2_saturation {P V W : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsStarProjection P) (hTr : Matrix.trace P = 1)
    (hV : Vᴴ = V) (hW : Wᴴ = W)
    (hTV : P * V + V * P = V) (hTW : P * W + W * P = W) :
    4 * (qgtMetric P V V * qgtMetric P W W - qgtMetric P V W ^ 2) =
      qgtCurvature P V W ^ 2 := by
  set A := V * P
  set B := W * P
  set Q := (1 : Matrix (Fin 2) (Fin 2) ℂ) - P
  have hId : P * P = P := hP.isIdempotentElem.eq
  have hPh : Pᴴ = P := conjTranspose_eq_of_isStarProjection hP
  have hQId : Q * Q = Q := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hId]
    abel
  have hQTr : Matrix.trace Q = 1 := by
    simp only [Q, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, hTr]
    norm_num
  have hPA : P * A = 0 := by
    simpa [A, Matrix.mul_assoc] using proj_mul_tangent_mul_proj hId hTV
  have hPB : P * B = 0 := by
    simpa [B, Matrix.mul_assoc] using proj_mul_tangent_mul_proj hId hTW
  have hAP : A * P = A := by simp only [A, Matrix.mul_assoc, hId]
  have hBP : B * P = B := by simp only [B, Matrix.mul_assoc, hId]
  have hQA : Q * A = A := by
    simp only [Q, Matrix.sub_mul, Matrix.one_mul, hPA, sub_zero]
  have hQB : Q * B = B := by
    simp only [Q, Matrix.sub_mul, Matrix.one_mul, hPB, sub_zero]
  have hPAh : P * Aᴴ = Aᴴ := by
    have := congrArg conjTranspose hAP
    simpa [conjTranspose_mul, hPh] using this
  have hPBh : P * Bᴴ = Bᴴ := by
    have := congrArg conjTranspose hBP
    simpa [conjTranspose_mul, hPh] using this
  have hAhQ : Aᴴ * Q = Aᴴ := by
    have hQh : Qᴴ = Q := by simp [Q, hPh]
    have := congrArg conjTranspose hQA
    simpa [conjTranspose_mul, hQh] using this
  have hBhQ : Bᴴ * Q = Bᴴ := by
    have hQh : Qᴴ = Q := by simp [Q, hPh]
    have := congrArg conjTranspose hQB
    simpa [conjTranspose_mul, hQh] using this
  have hAA_comp : Aᴴ * A = Matrix.trace (Aᴴ * A) • P := by
    have h1 := rankOne_fin2_compress hId hTr (Aᴴ * A)
    have hL : P * (Aᴴ * A) * P = Aᴴ * A := by
      rw [← Matrix.mul_assoc, hPAh, Matrix.mul_assoc, hAP]
    have hR : P * (Aᴴ * A) = Aᴴ * A := by rw [← Matrix.mul_assoc, hPAh]
    rw [hL, hR] at h1
    exact h1
  have hBB_comp : Bᴴ * B = Matrix.trace (Bᴴ * B) • P := by
    have h1 := rankOne_fin2_compress hId hTr (Bᴴ * B)
    have hL : P * (Bᴴ * B) * P = Bᴴ * B := by
      rw [← Matrix.mul_assoc, hPBh, Matrix.mul_assoc, hBP]
    have hR : P * (Bᴴ * B) = Bᴴ * B := by rw [← Matrix.mul_assoc, hPBh]
    rw [hL, hR] at h1
    exact h1
  have hABh_comp : A * Bᴴ = Matrix.trace (Bᴴ * A) • Q := by
    have h1 := rankOne_fin2_compress hQId hQTr (A * Bᴴ)
    have hL : Q * (A * Bᴴ) * Q = A * Bᴴ := by
      rw [← Matrix.mul_assoc, hQA, Matrix.mul_assoc, hBhQ]
    have hR : Q * (A * Bᴴ) = A * Bᴴ := by rw [← Matrix.mul_assoc, hQA]
    rw [hL, hR, trace_mul_comm A Bᴴ] at h1
    exact h1
  have hBAh_comp : B * Aᴴ = Matrix.trace (Aᴴ * B) • Q := by
    have h1 := rankOne_fin2_compress hQId hQTr (B * Aᴴ)
    have hL : Q * (B * Aᴴ) * Q = B * Aᴴ := by
      rw [← Matrix.mul_assoc, hQB, Matrix.mul_assoc, hAhQ]
    have hR : Q * (B * Aᴴ) = B * Aᴴ := by rw [← Matrix.mul_assoc, hQB]
    rw [hL, hR, trace_mul_comm B Aᴴ] at h1
    exact h1
  have hway1 : Matrix.trace ((Aᴴ * A) * (Bᴴ * B)) =
      Matrix.trace (Aᴴ * A) * Matrix.trace (Bᴴ * B) := by
    conv_lhs => rw [hAA_comp, hBB_comp]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      hId, hTr, mul_one]
  have hway2 : Matrix.trace ((Aᴴ * A) * (Bᴴ * B)) =
      Matrix.trace (Aᴴ * B) * Matrix.trace (Bᴴ * A) := by
    have hcyc : Matrix.trace ((Aᴴ * A) * (Bᴴ * B)) = Matrix.trace ((B * Aᴴ) * (A * Bᴴ)) := by
      calc Matrix.trace ((Aᴴ * A) * (Bᴴ * B))
          = Matrix.trace ((Aᴴ * A * Bᴴ) * B) := by simp [Matrix.mul_assoc]
        _ = Matrix.trace (B * (Aᴴ * A * Bᴴ)) := trace_mul_comm _ _
        _ = Matrix.trace ((B * Aᴴ) * (A * Bᴴ)) := by simp [Matrix.mul_assoc]
    rw [hcyc]
    conv_lhs => rw [hBAh_comp, hABh_comp]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      hQId, hQTr, mul_one]
  have hdet0 : Matrix.trace (Aᴴ * A) * Matrix.trace (Bᴴ * B) =
      Matrix.trace (Aᴴ * B) * Matrix.trace (Bᴴ * A) := hway1.symm.trans hway2
  have eVV : qgt P V V = Matrix.trace (Aᴴ * A) := qgt_eq_frobenius hP hV V
  have eWW : qgt P W W = Matrix.trace (Bᴴ * B) := qgt_eq_frobenius hP hW W
  have eVW : qgt P V W = Matrix.trace (Aᴴ * B) := qgt_eq_frobenius hP hV W
  have hBA : Matrix.trace (Bᴴ * A) = conj (Matrix.trace (Aᴴ * B)) := frob_herm A B
  have hAA : (Matrix.trace (Aᴴ * A)).im = 0 := by rw [← eVV]; exact qgt_self_im hP hV
  have hBB : (Matrix.trace (Bᴴ * B)).im = 0 := by rw [← eWW]; exact qgt_self_im hP hW
  rw [hBA] at hdet0
  have hre := congrArg Complex.re hdet0
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, hAA, hBB,
    mul_zero, sub_zero] at hre
  unfold qgtMetric qgtCurvature
  rw [eVV, eWW, eVW]
  nlinarith [hre]

/-- Directional derivative of `lowerProjector` is Hermitian. -/
lemma lowerProjectorDeriv_conjTranspose (v : Fin 3 → ℝ) :
    (GeometricFlux.Pauli.lowerProjectorDeriv v)ᴴ = GeometricFlux.Pauli.lowerProjectorDeriv v := by
  have h := GeometricFlux.Pauli.sigma_isHermitian v
  change (-(2 : ℂ)⁻¹ • GeometricFlux.Pauli.sigma v)ᴴ =
    -(2 : ℂ)⁻¹ • GeometricFlux.Pauli.sigma v
  rw [conjTranspose_smul, h.eq]
  simp

/-- Directional derivative along any vector orthogonal to `n` is tangent to `lowerProjector n`. -/
lemma lowerProjectorDeriv_isTangent (n v : Fin 3 → ℝ) (hdot : n ⬝ᵥ v = 0) :
    GeometricFlux.Pauli.lowerProjector n * GeometricFlux.Pauli.lowerProjectorDeriv v +
      GeometricFlux.Pauli.lowerProjectorDeriv v * GeometricFlux.Pauli.lowerProjector n =
      GeometricFlux.Pauli.lowerProjectorDeriv v := by
  have hdot' : n 0 * v 0 + n 1 * v 1 + n 2 * v 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hdot
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.mul_apply,
      GeometricFlux.Pauli.lowerProjector, GeometricFlux.Pauli.lowerProjectorDeriv,
      GeometricFlux.Pauli.sigma, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
    apply Complex.ext <;> simp <;> nlinarith [hdot']

/-- Specialization to the spherical Pauli projector: the QGT determinant equals
`(sin θ / 2)² / 4`, matching `SphericalGeometry.spherical_curvature`. -/
theorem pauli_spherical_qgt_saturation (θ φ : ℝ) :
    let P := GeometricFlux.Pauli.lowerProjector (ofLp (GeometricFlux.SphericalGeometry.spherical θ φ))
    let V := GeometricFlux.Pauli.lowerProjectorDeriv
      (ofLp (GeometricFlux.SphericalGeometry.polarTangent θ φ))
    let W := GeometricFlux.Pauli.lowerProjectorDeriv
      (ofLp (GeometricFlux.SphericalGeometry.azimuthalTangent θ φ))
    4 * (qgtMetric P V V * qgtMetric P W W - qgtMetric P V W ^ 2) =
      GeometricFlux.SphericalGeometry.curvatureDensity θ ^ 2 := by
  intro P V W
  have hdot1 : ofLp (GeometricFlux.SphericalGeometry.spherical θ φ) ⬝ᵥ
      ofLp (GeometricFlux.SphericalGeometry.spherical θ φ) = 1 := by
    simp only [GeometricFlux.SphericalGeometry.spherical, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.sin_sq_add_cos_sq φ
    nlinarith
  have hP : IsStarProjection P := {
    isIdempotentElem := GeometricFlux.Pauli.lowerProjector_mul_self _ hdot1
    isSelfAdjoint := by
      rw [IsSelfAdjoint, star_eq_conjTranspose]
      exact (GeometricFlux.Pauli.lowerProjector_isHermitian _).eq
  }
  have hTr : Matrix.trace P = 1 := GeometricFlux.Pauli.trace_lowerProjector _
  have hV : Vᴴ = V := lowerProjectorDeriv_conjTranspose _
  have hW : Wᴴ = W := lowerProjectorDeriv_conjTranspose _
  have hdotV : ofLp (GeometricFlux.SphericalGeometry.spherical θ φ) ⬝ᵥ
      ofLp (GeometricFlux.SphericalGeometry.polarTangent θ φ) = 0 := by
    simp only [GeometricFlux.SphericalGeometry.spherical,
      GeometricFlux.SphericalGeometry.polarTangent, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination Real.sin θ * Real.cos θ * Real.sin_sq_add_cos_sq φ
  have hdotW : ofLp (GeometricFlux.SphericalGeometry.spherical θ φ) ⬝ᵥ
      ofLp (GeometricFlux.SphericalGeometry.azimuthalTangent θ φ) = 0 := by
    simp only [GeometricFlux.SphericalGeometry.spherical,
      GeometricFlux.SphericalGeometry.azimuthalTangent, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hTV : P * V + V * P = V := lowerProjectorDeriv_isTangent _ _ hdotV
  have hTW : P * W + W * P = W := lowerProjectorDeriv_isTangent _ _ hdotW
  rw [qgt_rankOne_fin2_saturation hP hTr hV hW hTV hTW]
  have hcurv : (-(qgtCurvature P V W) : ℂ) =
      (GeometricFlux.SphericalGeometry.curvatureDensity θ : ℂ) := by
    rw [← matrixCurvature_eq_neg_qgtCurvature hP hV hW]
    exact GeometricFlux.SphericalGeometry.spherical_curvature θ φ
  have hreal : -qgtCurvature P V W = GeometricFlux.SphericalGeometry.curvatureDensity θ := by
    exact_mod_cast hcurv
  have hsq : (-qgtCurvature P V W) ^ 2 = GeometricFlux.SphericalGeometry.curvatureDensity θ ^ 2 := by
    rw [hreal]
  simpa [neg_sq] using hsq

end RankOneDimTwo

/-! ### Strict positivity witness in `ℂ³` -/

section DimThreeWitness

/-- Explicit rank-1 projector `diag(1, 0, 0)` in `ℂ³`. -/
def proj3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- First Hermitian tangent `E₀₁ + E₁₀` at `proj3`. -/
def tang3V : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

/-- Second Hermitian tangent `E₀₂ + E₂₀` at `proj3`. -/
def tang3W : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

/-- Strict positivity in `d = 3`: there exists a rank-1 orthogonal projector in `ℂ³`
and Hermitian tangent variations with `4 (g_VV g_WW - g_VW²) > Ω_VW²`. With
`qgt_rankOne_fin2_saturation` (the `ℂ²` case saturates) and the elementary `Fin 1`
case (where `trace P = 1` and tangency force `V = W = 0`), this identifies `d = 3`
as the first dimension admitting a positive QGT determinant residual on rank-1
projectors. -/
theorem qgt_strict_pos_dim_three :
    ∃ (P V W : Matrix (Fin 3) (Fin 3) ℂ),
      IsStarProjection P ∧ Matrix.trace P = 1 ∧
      Vᴴ = V ∧ Wᴴ = W ∧
      P * V + V * P = V ∧ P * W + W * P = W ∧
      qgtCurvature P V W ^ 2 <
        4 * (qgtMetric P V V * qgtMetric P W W - qgtMetric P V W ^ 2) := by
  refine ⟨proj3, tang3V, tang3W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change proj3 * proj3 = proj3
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [proj3, Matrix.mul_apply]
    · rw [IsSelfAdjoint, star_eq_conjTranspose]
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj3]
  · simp [proj3, Matrix.trace, Matrix.diag]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [tang3V]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [tang3W]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [proj3, tang3V, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [proj3, tang3W, Matrix.mul_apply]
  · have hVV : qgtMetric proj3 tang3V tang3V = 1 := by
      simp [qgtMetric, qgt, proj3, tang3V, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_three]
    have hWW : qgtMetric proj3 tang3W tang3W = 1 := by
      simp [qgtMetric, qgt, proj3, tang3W, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_three]
    have hVW : qgt proj3 tang3V tang3W = 0 := by
      simp [qgt, proj3, tang3V, tang3W, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_three]
    have hgVW : qgtMetric proj3 tang3V tang3W = 0 := by
      simp [qgtMetric, hVW]
    have hΩ : qgtCurvature proj3 tang3V tang3W = 0 := by
      simp [qgtCurvature, hVW]
    rw [hVV, hWW, hgVW, hΩ]
    norm_num

end DimThreeWitness

end GeometricFlux.QuantumGeometricTensor
