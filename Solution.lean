module

-- Importing all of `Mathlib` first gives `Solution.lean` the same ambient
-- instance environment as `Challenge.lean` (which imports all of Mathlib), so
-- elaborated statements are syntactically identical for the Palomar
-- Comparator. This covers both the `NormedCommRing ℂ` instance (previously
-- aligned by `Mathlib.Analysis.CStarAlgebra.Classes`, kept below) and the
-- `ContinuousSMul ℝ ℝ` instance inside `HasDerivAt`.
public import Mathlib
public import GeometricFlux.Pauli.Core
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.CStarAlgebra.Classes
public import GeometricFlux.SphericalAnalysis
public import GeometricFlux.SphericalCurvature
public import GeometricFlux.PauliEigenline
public import GeometricFlux.ScalarCocycle
public import GeometricFlux.Idempotent
public import GeometricFlux.Radial
public import GeometricFlux.BlochArea
public import GeometricFlux.CurvatureWinding
public import GeometricFlux.CurvatureWindingAudit
public import GeometricFlux.CurvatureWindingCartan
public import GeometricFlux.CylinderStokes
public import GeometricFlux.GaugeWinding
public import GeometricFlux.QuantumGeometricTensor

/-!
# Geometric flux: the checked statement surface

All vector signs use the lower Pauli projector. `sphericalFlux` is coordinate
integration, not by itself an abstract Chern-class construction. The two bundle
constructors are definition holes; their coordinate-change formulas below are
part of the required specification. Every theorem is proved in `Solution.lean`.
-/

@[expose] public section

open Filter Matrix Complex
open scoped Topology ComplexConjugate Matrix

namespace GeometricFlux.Challenge

noncomputable section

/-- Real Cartesian vectors and the Pauli symbol `n₀σ₁+n₁σ₂+n₂σ₃`. -/
abbrev Vec3 := Fin 3 → ℝ
def sigma (n : Vec3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(n 2 : ℂ), (n 0 : ℂ) - I * (n 1 : ℂ);
     (n 0 : ℂ) + I * (n 1 : ℂ), -(n 2 : ℂ)]

/-- The lower projector and its directional derivative. -/
def lowerProjector (n : Vec3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (1 - sigma n)
def projectorDeriv (a : Vec3) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(2 : ℂ)⁻¹ • sigma a

/-- `i Tr(P[D,E])`. -/
def matrixCurvature {m : Type*} [Fintype m]
    (P D E : Matrix m m ℂ) : ℂ := I * trace (P * (D * E - E * D))

/-- The spherical chart, its two tangent vectors, density, and flux integrals. -/
def spherical (θ φ : ℝ) : Vec3 :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]
def sphericalTheta (θ φ : ℝ) : Vec3 :=
  ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
def sphericalPhi (θ φ : ℝ) : Vec3 :=
  ![Real.sin θ * -Real.sin φ, Real.sin θ * Real.cos φ, 0]
def curvatureDensity (θ : ℝ) : ℝ := Real.sin θ / 2
def sphericalFlux (f : ℝ → ℝ) : ℝ :=
  ∫ _φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, f θ
def normalizedFlux (f : ℝ → ℝ) : ℝ := sphericalFlux f / (2 * Real.pi)

/-- The clutching phase and the north/south lower-eigenline sections. -/
def transition (φ : ℝ) : ℂ := Circle.exp φ
def north (θ φ : ℝ) : Fin 2 → ℂ :=
  ![-(Real.sin (θ / 2) : ℂ) * (Circle.exp (-φ) : ℂ), Real.cos (θ / 2)]
def south (θ φ : ℝ) : Fin 2 → ℂ :=
  ![-(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ) * transition φ]

/-- The real Berry connection `Re(i u† du)`. -/
def connection (u : ℝ → Fin 2 → ℂ) (φ : ℝ) : ℝ :=
  (I * ∑ j, conj (u φ j) * deriv (fun t => u t j) φ).re

/-- The positive intrinsic angle loop of period `p`. -/
def transitionAngleLoop (p : ℝ) : Path (0 : AddCircle p) 0 :=
  AddCircle.zsmulLoop p 0 1

/-- Rank-one scalar clutching over an arbitrary indexed open cover. -/
noncomputable def scalarBundle
    {𝕜 B ι : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
    (baseSet : ι → Set B) (isOpen_baseSet : ∀ i, IsOpen (baseSet i))
    (indexAt : B → ι) (mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x))
    (coordChange : ι → ι → B → 𝕜)
    (coordChange_self : ∀ i, ∀ x ∈ baseSet i, coordChange i i x = 1)
    (continuousOn_coordChange : ∀ i j,
      ContinuousOn (coordChange i j) (baseSet i ∩ baseSet j))
    (coordChange_comp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
      coordChange j k x * coordChange i j x = coordChange i k x) :
    VectorBundleCore 𝕜 B 𝕜 ι :=
  VectorBundleCore.ofScalar baseSet isOpen_baseSet indexAt mem_baseSet_at coordChange
    coordChange_self continuousOn_coordChange coordChange_comp

/-- Clutching two trivial complex lines by a circle-valued transition. -/
noncomputable def twoOpenCircleBundle {B : Type*} [TopologicalSpace B]
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (g : B → Circle) (hg : ContinuousOn g (U ∩ V)) :
    VectorBundleCore ℂ B ℂ Bool :=
  VectorBundleCore.ofTwoOpenCircle U V hU hV hUV g hg

/-- Vectors used for the radial obstruction, with their Euclidean norm. -/
abbrev EuclideanVec3 := EuclideanSpace ℝ (Fin 3)

/-- The normalized projector, with `normalize 0 = 0` giving a conventional origin value. -/
def extendedProjector (n : EuclideanVec3) : Matrix (Fin 2) (Fin 2) ℂ :=
  lowerProjector (WithLp.ofLp (NormedSpace.normalize n))

/-- Spatial curvature assembled from genuine Fréchet derivatives. -/
def extendedCurvature (n a b : EuclideanVec3) : ℂ :=
  matrixCurvature (extendedProjector n)
    (fderiv ℝ extendedProjector n a) (fderiv ℝ extendedProjector n b)

/-- Degree-`n` azimuthal suspension of the Pauli charts, curvature density, and loop. -/
def degreeAzimuth (n : ℤ) (φ : ℝ) : ℝ := (n : ℝ) * φ
def twistedNorth (n : ℤ) (θ φ : ℝ) : Fin 2 → ℂ := north θ (degreeAzimuth n φ)
def twistedSouth (n : ℤ) (θ φ : ℝ) : Fin 2 → ℂ := south θ (degreeAzimuth n φ)
def twistedCurvatureDensity (n : ℤ) (θ : ℝ) : ℝ := (n : ℝ) * curvatureDensity θ
def twistedTransitionAngleLoop (n : ℤ) : Path (0 : AddCircle (2 * Real.pi)) 0 :=
  AddCircle.zsmulLoop (2 * Real.pi) 0 n

/-- Two-coordinate Berry connection coefficients and exterior derivative `∂θ Aφ - ∂φ Aθ`. -/
def connectionTheta (u : ℝ → ℝ → Fin 2 → ℂ) (θ φ : ℝ) : ℝ := connection (fun t => u t φ) θ
def connectionPhi (u : ℝ → ℝ → Fin 2 → ℂ) (θ φ : ℝ) : ℝ := connection (u θ) φ
def coordinateCurvature (u : ℝ → ℝ → Fin 2 → ℂ) (θ φ : ℝ) : ℝ :=
  deriv (fun t => connectionPhi u t φ) θ - deriv (fun t => connectionTheta u θ t) φ

/-- Real Berry connection and `U(1)` gauge action on a complex inner-product space. -/
def hilbertConnection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] (u : ℝ → E) (x : ℝ) : ℝ :=
  (I * inner ℂ (u x) (deriv u x)).re
def gaugeAction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] (χ : ℝ → ℝ) (u : ℝ → E) (x : ℝ) : E :=
  Complex.exp (I * (χ x : ℂ)) • u x

/-! ### 1. General Pauli-projector curvature -/

theorem general_projector_curvature (n a b : Vec3) :
    matrixCurvature (lowerProjector n) (projectorDeriv a) (projectorDeriv b) =
      (((n ⬝ᵥ (a ⨯₃ b)) / 2 : ℝ) : ℂ) := by
  exact GeometricFlux.Pauli.curvature n a b

/-! ### 2. Spherical curvature and coordinate flux -/

theorem spherical_curvature (θ φ : ℝ) :
    matrixCurvature (lowerProjector (spherical θ φ))
      (projectorDeriv (sphericalTheta θ φ)) (projectorDeriv (sphericalPhi θ φ)) =
      (curvatureDensity θ : ℂ) := by
  have hφ : sphericalPhi θ φ =
      WithLp.ofLp (GeometricFlux.SphericalGeometry.azimuthalTangent θ φ) := by
    funext i
    fin_cases i <;> simp [sphericalPhi,
      GeometricFlux.SphericalGeometry.azimuthalTangent, mul_neg, neg_mul]
  rw [hφ]
  exact GeometricFlux.SphericalGeometry.spherical_curvature θ φ

theorem spherical_curvature_from_derivatives (θ φ : ℝ) :
    let V : Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => deriv (fun t => lowerProjector (spherical t φ) i j) θ
    let W : Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => deriv (fun t => lowerProjector (spherical θ t) i j) φ
    matrixCurvature (lowerProjector (spherical θ φ)) V W = (curvatureDensity θ : ℂ) := by
  dsimp only
  have hθ : (fun i j => deriv (fun t => lowerProjector (spherical t φ) i j) θ) =
      projectorDeriv (sphericalTheta θ φ) := by
    ext i j
    exact (GeometricFlux.Pauli.hasDerivAt_lowerProjector_apply
      (GeometricFlux.SphericalGeometry.hasDerivAt_spherical_coordinates_theta θ φ) i j).deriv
  have hφvec : sphericalPhi θ φ =
      WithLp.ofLp (GeometricFlux.SphericalGeometry.azimuthalTangent θ φ) := by
    funext i
    fin_cases i <;> simp [sphericalPhi,
      GeometricFlux.SphericalGeometry.azimuthalTangent, mul_neg, neg_mul]
  have hφ : (fun i j => deriv (fun t => lowerProjector (spherical θ t) i j) φ) =
      projectorDeriv (sphericalPhi θ φ) := by
    rw [hφvec]
    ext i j
    exact (GeometricFlux.Pauli.hasDerivAt_lowerProjector_apply
      (GeometricFlux.SphericalGeometry.hasDerivAt_spherical_coordinates_phi θ φ) i j).deriv
  rw [hθ, hφ]
  exact spherical_curvature θ φ

@[simp] theorem sphericalFlux_curvatureDensity :
    sphericalFlux curvatureDensity = 2 * Real.pi := by
  exact GeometricFlux.SphericalGeometry.sphericalFlux_curvatureDensity

@[simp] theorem normalizedFlux_curvatureDensity :
    normalizedFlux curvatureDensity = 1 := by
  exact GeometricFlux.SphericalGeometry.normalizedFlux_curvatureDensity

/-! ### 3. Two charts, Berry gauge, and intrinsic winding -/

@[simp] theorem south_eq_transition_north (θ φ : ℝ) :
    south θ φ = transition φ • north θ φ := by
  funext j
  fin_cases j
  · change -(Real.sin (θ / 2) : ℂ) =
      transition φ * (-(Real.sin (θ / 2) : ℂ) * (Circle.exp (-φ) : ℂ))
    rw [show transition φ * (-(Real.sin (θ / 2) : ℂ) * (Circle.exp (-φ) : ℂ)) =
        -(Real.sin (θ / 2) : ℂ) * (transition φ * (Circle.exp (-φ) : ℂ)) by ring]
    have ht : transition φ * (Circle.exp (-φ) : ℂ) = 1 := by
      simpa only [transition, PauliEigenline.transition] using
        PauliEigenline.transition_mul_exp_neg φ
    rw [ht]
    ring
  · change (Real.cos (θ / 2) : ℂ) * transition φ =
      transition φ * (Real.cos (θ / 2) : ℂ)
    ring

private theorem sin_two_mul_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  have h := Real.sin_two_mul (θ / 2)
  rwa [show 2 * (θ / 2) = θ by ring] at h

private theorem cos_two_mul_half (θ : ℝ) :
    Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul' (θ / 2)
  rwa [show 2 * (θ / 2) = θ by ring] at h

private theorem circle_exp_neg (φ : ℝ) :
    (Circle.exp (-φ) : ℂ) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I := by
  have h : (Circle.exp (-φ) : ℂ) = Complex.exp (((-φ : ℝ) : ℂ) * I) := by
    simpa using Circle.coe_exp (-φ)
  rw [h, Complex.exp_ofReal_mul_I (-φ)]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private theorem circle_exp_pos (φ : ℝ) :
    (Circle.exp φ : ℂ) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I := by
  have h : (Circle.exp φ : ℂ) = Complex.exp (((φ : ℝ) : ℂ) * I) :=
    Circle.coe_exp φ
  rw [h, Complex.exp_ofReal_mul_I φ]

private theorem normSq_circle_exp_neg (φ : ℝ) :
    Complex.normSq (Circle.exp (-φ) : ℂ) = 1 := by
  rw [circle_exp_neg]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.sin_sq_add_cos_sq φ]

private theorem normSq_circle_exp_pos (φ : ℝ) :
    Complex.normSq (Circle.exp φ : ℂ) = 1 := by
  rw [circle_exp_pos]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.sin_sq_add_cos_sq φ]

private theorem north_eq (θ φ : ℝ) :
    north θ φ = ![(-(Real.sin (θ / 2) : ℂ) * (Real.cos φ : ℂ) +
                  (Real.sin (θ / 2) : ℂ) * (Real.sin φ : ℂ) * I), (Real.cos (θ / 2) : ℂ)] := by
  funext i
  fin_cases i
  · change -(Real.sin (θ / 2) : ℂ) * (Circle.exp (-φ) : ℂ) =
      -(Real.sin (θ / 2) : ℂ) * (Real.cos φ : ℂ) + (Real.sin (θ / 2) : ℂ) * (Real.sin φ : ℂ) * I
    rw [circle_exp_neg]
    ring
  · rfl

private theorem south_eq (θ φ : ℝ) :
    south θ φ = ![(-(Real.sin (θ / 2)) : ℂ),
                (Real.cos (θ / 2) : ℂ) * (Real.cos φ : ℂ) +
                  (Real.cos (θ / 2) : ℂ) * (Real.sin φ : ℂ) * I] := by
  funext i
  fin_cases i
  · rfl
  · change (Real.cos (θ / 2) : ℂ) * transition φ =
      (Real.cos (θ / 2) : ℂ) * (Real.cos φ : ℂ) + (Real.cos (θ / 2) : ℂ) * (Real.sin φ : ℂ) * I
    rw [transition, circle_exp_pos]
    ring

private theorem sigma_row0 (a : Fin 3 → ℝ) (v : Fin 2 → ℂ) :
    (sigma a *ᵥ v) 0 = (a 2 : ℂ) * v 0 + ((a 0 : ℂ) - I * (a 1 : ℂ)) * v 1 := by
  simp [sigma, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem sigma_row1 (a : Fin 3 → ℝ) (v : Fin 2 → ℂ) :
    (sigma a *ᵥ v) 1 = ((a 0 : ℂ) + I * (a 1 : ℂ)) * v 0 - (a 2 : ℂ) * v 1 := by
  simp [sigma, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem eig_row0 (s c cf sf : ℝ) (hs : s ^ 2 + c ^ 2 = 1) (_hp : cf ^ 2 + sf ^ 2 = 1) :
    (sigma ![2 * s * c * cf, 2 * s * c * sf, c ^ 2 - s ^ 2] *ᵥ
        ![(-((s : ℂ) * (cf : ℂ)) + (s : ℂ) * (sf : ℂ) * I), (c : ℂ)]) 0
      = -(-((s : ℂ) * (cf : ℂ)) + (s : ℂ) * (sf : ℂ) * I) := by
  rw [sigma_row0]
  apply Complex.ext
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    push_cast
    ring_nf
    linear_combination (s * cf) * hs
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    push_cast
    ring_nf
    linear_combination (-(s * sf)) * hs

private theorem eig_row1 (s c cf sf : ℝ) (hs : s ^ 2 + c ^ 2 = 1) (hp : cf ^ 2 + sf ^ 2 = 1) :
    (sigma ![2 * s * c * cf, 2 * s * c * sf, c ^ 2 - s ^ 2] *ᵥ
        ![(-((s : ℂ) * (cf : ℂ)) + (s : ℂ) * (sf : ℂ) * I), (c : ℂ)]) 1 = -(c : ℂ) := by
  rw [sigma_row1]
  apply Complex.ext
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    push_cast
    ring_nf
    linear_combination (-2 * s ^ 2 * c) * hp + (-c) * hs
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    push_cast
    ring

private theorem eig_row0_S (s c cf sf : ℝ) (hs : s ^ 2 + c ^ 2 = 1) (hp : cf ^ 2 + sf ^ 2 = 1) :
    (sigma ![2 * s * c * cf, 2 * s * c * sf, c ^ 2 - s ^ 2] *ᵥ
        ![(-(s : ℂ)), ((c : ℂ) * (cf : ℂ) + (c : ℂ) * (sf : ℂ) * I)]) 0 = (s : ℂ) := by
  rw [sigma_row0]
  apply Complex.ext
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    push_cast
    ring_nf
    linear_combination (s) * hs + (2 * s * c ^ 2) * hp
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    push_cast
    ring

private theorem eig_row1_S (s c cf sf : ℝ) (hs : s ^ 2 + c ^ 2 = 1) (_hp : cf ^ 2 + sf ^ 2 = 1) :
    (sigma ![2 * s * c * cf, 2 * s * c * sf, c ^ 2 - s ^ 2] *ᵥ
        ![(-(s : ℂ)), ((c : ℂ) * (cf : ℂ) + (c : ℂ) * (sf : ℂ) * I)]) 1
      = -((c : ℂ) * (cf : ℂ) + (c : ℂ) * (sf : ℂ) * I) := by
  rw [sigma_row1]
  apply Complex.ext
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    push_cast
    ring_nf
    linear_combination (-(c * cf)) * hs
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    push_cast
    ring_nf
    linear_combination (-(c * sf)) * hs

/-- The northern section is a lower eigenvector of the Pauli matrix. -/
theorem sigma_mulVec_north (θ φ : ℝ) :
    sigma (spherical θ φ) *ᵥ north θ φ = -north θ φ := by
  have hs : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have hp : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq φ]
  rw [north_eq, show spherical θ φ = ![2 * Real.sin (θ / 2) * Real.cos (θ / 2) * Real.cos φ,
      2 * Real.sin (θ / 2) * Real.cos (θ / 2) * Real.sin φ,
      Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2] by
    simp only [spherical]
    rw [sin_two_mul_half θ, cos_two_mul_half θ]]
  funext i
  fin_cases i
  · simpa using eig_row0 _ _ _ _ hs hp
  · simpa using eig_row1 _ _ _ _ hs hp

/-- The southern section is a lower eigenvector of the Pauli matrix. -/
theorem sigma_mulVec_south (θ φ : ℝ) :
    sigma (spherical θ φ) *ᵥ south θ φ = -south θ φ := by
  have hs : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have hp : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq φ]
  rw [south_eq, show spherical θ φ = ![2 * Real.sin (θ / 2) * Real.cos (θ / 2) * Real.cos φ,
      2 * Real.sin (θ / 2) * Real.cos (θ / 2) * Real.sin φ,
      Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2] by
    simp only [spherical]
    rw [sin_two_mul_half θ, cos_two_mul_half θ]]
  funext i
  fin_cases i
  · simpa using eig_row0_S _ _ _ _ hs hp
  · simpa using eig_row1_S _ _ _ _ hs hp

/-- The northern section has squared component-sum norm one. -/
theorem north_normalized (θ φ : ℝ) :
    (∑ j, Complex.normSq (north θ φ j)) = 1 := by
  simp only [north, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, normSq_circle_exp_neg]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- The southern section has squared component-sum norm one. -/
theorem south_normalized (θ φ : ℝ) :
    (∑ j, Complex.normSq (south θ φ j)) = 1 := by
  simp only [south, transition, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, normSq_circle_exp_pos]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

theorem connection_north (θ φ : ℝ) :
    connection (north θ) φ = Real.sin (θ / 2) ^ 2 := by
  have hu : ∀ j, DifferentiableAt ℝ (fun t => north θ t j) φ := by
    intro j
    fin_cases j
    · exact (PauliEigenline.hasDerivAt_north_zero θ φ).differentiableAt
    · exact (PauliEigenline.hasDerivAt_north_one θ φ).differentiableAt
  unfold connection
  rw [← PauliEigenline.connectionRe_toLp_apply (north θ) φ hu]
  exact PauliEigenline.connection_north θ φ

theorem connection_south (θ φ : ℝ) :
    connection (south θ) φ = -Real.cos (θ / 2) ^ 2 := by
  have heq : (fun t => PauliEigenline.transition t • PauliEigenline.north θ t) =
      PauliEigenline.south θ := by
    funext t
    exact (PauliEigenline.south_eq_transition_north θ t).symm
  have huS : DifferentiableAt ℝ (PauliEigenline.south θ) φ := by
    rw [← heq]
    exact ((PauliEigenline.hasDerivAt_transition φ).smul
      (PauliEigenline.differentiableAt_north θ φ).hasDerivAt).differentiableAt
  have hu : ∀ j, DifferentiableAt ℝ (fun t => south θ t j) φ := by
    exact (differentiableAt_piLp 2).1 huS
  unfold connection
  rw [← PauliEigenline.connectionRe_toLp_apply (south θ) φ hu]
  exact PauliEigenline.connection_south θ φ

theorem connection_north_sub_south (θ φ : ℝ) :
    connection (north θ) φ - connection (south θ) φ = 1 := by
  rw [connection_north, connection_south]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

theorem windingNumber_transitionAngleLoop {p : ℝ} [Fact (0 < p)] :
    AddCircle.windingNumber (.of (.mk (transitionAngleLoop p))) = 1 := by
  exact GeometricFlux.windingNumber_exponentialLoop

theorem homeomorphCircle_transitionAngleLoop (t : unitInterval) :
    AddCircle.homeomorphCircle' (transitionAngleLoop (2 * Real.pi) t) =
      Circle.exp ((t : ℝ) * (2 * Real.pi)) := by
  exact GeometricFlux.homeomorphCircle_exponentialLoop t

/-! ### 4. Scalar-cocycle clutching and differentiable idempotents -/

@[simp] theorem scalarBundle_coordChange_apply
    {𝕜 B ι : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
    (baseSet : ι → Set B) (isOpen_baseSet : ∀ i, IsOpen (baseSet i))
    (indexAt : B → ι) (mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x))
    (coordChange : ι → ι → B → 𝕜)
    (coordChange_self : ∀ i, ∀ x ∈ baseSet i, coordChange i i x = 1)
    (continuousOn_coordChange : ∀ i j,
      ContinuousOn (coordChange i j) (baseSet i ∩ baseSet j))
    (coordChange_comp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
      coordChange j k x * coordChange i j x = coordChange i k x)
    (i j : ι) (x : B) (v : 𝕜) :
    (scalarBundle baseSet isOpen_baseSet indexAt mem_baseSet_at coordChange
      coordChange_self continuousOn_coordChange coordChange_comp).coordChange i j x v =
        coordChange i j x * v := by
  exact VectorBundleCore.ofScalar_coordChange_apply baseSet isOpen_baseSet indexAt
    mem_baseSet_at coordChange coordChange_self continuousOn_coordChange coordChange_comp i j x v

@[simp] theorem twoOpenCircleBundle_coordChange {B : Type*} [TopologicalSpace B]
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (g : B → Circle) (hg : ContinuousOn g (U ∩ V)) (x : B) (v : ℂ) :
    (twoOpenCircleBundle U V hU hV hUV g hg).coordChange false true x v =
      (g x : ℂ) * v := by
  exact VectorBundleCore.ofTwoOpenCircle_coordChange U V hU hV hUV g hg x v

theorem differentiable_idempotent_tangent
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
    {P : 𝕜 → A} {x : 𝕜} (hP : DifferentiableAt 𝕜 P x)
    (hId : ∀ᶠ y in 𝓝 x, IsIdempotentElem (P y)) :
    deriv P x * P x + P x * deriv P x = deriv P x := by
  exact hP.deriv_isIdempotentTangent hId

theorem trace_eq_zero_of_idempotent_tangent
    {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {P D : Matrix n n R} (hP : IsIdempotentElem P) (hD : D * P + P * D = D) :
    trace D = 0 := by
  exact IsIdempotentElem.Tangent.trace_eq_zero hP hD

/-! ### 5. Degree `−2` radial scaling and the origin obstruction -/

theorem extendedCurvature_smul_of_pos {n a b : EuclideanVec3} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    extendedCurvature (r • n) a b = (r ^ 2 : ℝ)⁻¹ • extendedCurvature n a b := by
  exact GeometricFlux.extendedCurvature_smul_of_pos hn hr

theorem no_continuous_extendedProjector_extension :
    ¬ ∃ F : EuclideanVec3 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ n, n ≠ 0 → F n = extendedProjector n) ∧ ContinuousAt F 0 := by
  exact GeometricFlux.no_continuous_extendedProjector_extension

theorem not_continuousAt_extendedProjector_zero :
    ¬ ContinuousAt extendedProjector 0 := by
  exact GeometricFlux.not_continuousAt_extendedProjector_zero

/-! ### 6. Structural curvature--winding correspondence, Stokes, gauge lift, and Cartan `dA = F` -/

local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

theorem structural_curvature_winding_correspondence (n : ℤ) (θ₀ : ℝ) :
    sphericalFlux (twistedCurvatureDensity n) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (connection (twistedNorth n θ₀) φ - connection (twistedSouth n θ₀) φ)) ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (connection (twistedNorth n θ₀) φ - connection (twistedSouth n θ₀) φ)) =
        2 * Real.pi *
          (AddCircle.windingNumber (.of (.mk (twistedTransitionAngleLoop n))) : ℝ) := by
  exact GeometricFlux.CurvatureWinding.structural_curvature_winding_correspondence n θ₀

theorem normalizedFlux_twisted_eq_windingNumber (n : ℤ) (θ₀ : ℝ) :
    normalizedFlux (twistedCurvatureDensity n) =
      (AddCircle.windingNumber (.of (.mk (twistedTransitionAngleLoop n))) : ℝ) := by
  exact GeometricFlux.CurvatureWinding.normalizedFlux_twisted_eq_windingNumber n θ₀

theorem structural_curvature_winding_correspondence_degree_one (θ₀ : ℝ) :
    sphericalFlux curvatureDensity =
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (connection (north θ₀) φ - connection (south θ₀) φ)) ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (connection (north θ₀) φ - connection (south θ₀) φ)) =
        2 * Real.pi *
          (AddCircle.windingNumber (.of (.mk (transitionAngleLoop (2 * Real.pi)))) : ℝ) := by
  exact GeometricFlux.CurvatureWinding.structural_curvature_winding_correspondence_degree_one θ₀

theorem sphericalFlux_eq_equatorial_integral :
    sphericalFlux curvatureDensity =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (connection (north (Real.pi / 2)) φ - connection (south (Real.pi / 2)) φ) := by
  have hN : GeometricFlux.CylinderStokes.northConnection (Real.pi / 2) =
      connection (north (Real.pi / 2)) := by
    funext φ
    rw [GeometricFlux.CylinderStokes.northConnection, PauliEigenline.connection_north,
      connection_north]
  have hS : GeometricFlux.CylinderStokes.southConnection (Real.pi / 2) =
      connection (south (Real.pi / 2)) := by
    funext φ
    rw [GeometricFlux.CylinderStokes.southConnection, PauliEigenline.connection_south,
      connection_south]
  change GeometricFlux.SphericalGeometry.sphericalFlux
      GeometricFlux.SphericalGeometry.curvatureDensity = _
  simpa only [hN, hS] using GeometricFlux.CylinderStokes.sphericalFlux_eq_equatorial_integral

theorem integral_connectionRe_sub_gauge_eq_two_pi_mul_winding
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {p : ℝ} [Fact (0 < p)] {x : AddCircle p}
    (γ : Path x x) (lift : C(unitInterval, ℝ))
    (hlift : ((↑) : ℝ → AddCircle p) ∘ lift = γ)
    (χ : ℝ → ℝ) (u : ℝ → E)
    (hχ : Differentiable ℝ χ) (hχ' : Continuous (deriv χ))
    (hu : Differentiable ℝ u) (hun : ∀ t, ‖u t‖ = 1)
    (hχ_lift : ∀ t : unitInterval, χ t = (2 * Real.pi / p) * lift t) :
    ∫ t in (0 : ℝ)..1, (hilbertConnection u t - hilbertConnection (gaugeAction χ u) t) =
      2 * Real.pi * (AddCircle.windingNumber (.of (.mk γ)) : ℝ) := by
  exact GeometricFlux.GaugeWinding.integral_connectionRe_sub_gauge_eq_two_pi_mul_winding
    γ lift hlift χ u hχ hχ' hu hun hχ_lift

theorem spherical_curvature_from_connection (θ φ : ℝ) :
    matrixCurvature (lowerProjector (spherical θ φ))
      (projectorDeriv (sphericalTheta θ φ)) (projectorDeriv (sphericalPhi θ φ)) =
      (coordinateCurvature north θ φ : ℂ) := by
  have hφ : sphericalPhi θ φ =
      WithLp.ofLp (GeometricFlux.SphericalGeometry.azimuthalTangent θ φ) := by
    funext i
    fin_cases i <;> simp [sphericalPhi,
      GeometricFlux.SphericalGeometry.azimuthalTangent, mul_neg, neg_mul]
  rw [hφ]
  exact GeometricFlux.CurvatureWindingCartan.spherical_curvature_from_connection θ φ

/-! ### 7. Pole obstruction, latitude-cut independence, and band-flux cancellation -/

def northCoefficient (θ : ℝ) : ℝ := (1 - Real.cos θ) / 2
def southCoefficient (θ : ℝ) : ℝ := -(1 + Real.cos θ) / 2
def complementCurvatureDensity (θ : ℝ) : ℝ := -curvatureDensity θ

private theorem curvatureDensity_continuous : Continuous curvatureDensity := by
  unfold curvatureDensity
  exact Real.continuous_sin.div_const 2

/-- Azimuthal-ansatz scope: no everywhere differentiable polar primitive of curvatureDensity has equal pole values. -/
theorem no_global_regular_gauge :
    ¬ ∃ a : ℝ → ℝ, (∀ θ, HasDerivAt a (curvatureDensity θ) θ) ∧ a 0 = a Real.pi := by
  rintro ⟨a, ha, hpole⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => ha x)
    (curvatureDensity_continuous.intervalIntegrable 0 Real.pi)
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, curvatureDensity θ) = 1 :=
    GeometricFlux.SphericalGeometry.integral_curvatureDensity
  linarith

private theorem northCoefficient_derivative (θ : ℝ) :
    HasDerivAt northCoefficient (curvatureDensity θ) θ := by
  have h := PauliEigenline.hasDerivAt_connection_north θ
  have hf : northCoefficient = fun t => Berry.connectionRe (PauliEigenline.north t) 0 := by
    funext t
    exact (PauliEigenline.connection_north_half t 0).symm
  rw [hf]
  simpa [curvatureDensity] using h

private theorem southCoefficient_derivative (θ : ℝ) :
    HasDerivAt southCoefficient (curvatureDensity θ) θ := by
  have hN := northCoefficient_derivative θ
  have hsub := hN.sub_const (1 : ℝ)
  have heq : southCoefficient = fun t => northCoefficient t - 1 := by
    funext t
    simp only [northCoefficient, southCoefficient]
    ring
  rw [heq]
  simpa using hsub

private theorem northCoefficient_zero : northCoefficient 0 = 0 := by
  simp [northCoefficient]

private theorem southCoefficient_pi : southCoefficient Real.pi = 0 := by
  simp [southCoefficient]

theorem flux_is_transition_jump (θ₀ : ℝ) :
    (∫ θ in (0 : ℝ)..θ₀, curvatureDensity θ) + (∫ θ in θ₀..Real.pi, curvatureDensity θ) =
      northCoefficient θ₀ - southCoefficient θ₀ := by
  have hN := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => northCoefficient_derivative x) (curvatureDensity_continuous.intervalIntegrable 0 θ₀)
  have hS := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => southCoefficient_derivative x) (curvatureDensity_continuous.intervalIntegrable θ₀ Real.pi)
  rw [hN, hS, northCoefficient_zero, southCoefficient_pi]
  ring

theorem flux_one_at_every_cut (θ₀ : ℝ) :
    (∫ θ in (0 : ℝ)..θ₀, curvatureDensity θ) + (∫ θ in θ₀..Real.pi, curvatureDensity θ) = 1 := by
  rw [flux_is_transition_jump]
  simp only [northCoefficient, southCoefficient]
  ring

private theorem matrixCurvature_compl {m : Type*} [Fintype m] [DecidableEq m]
    (P D E : Matrix m m ℂ) :
    matrixCurvature (1 - P) D E = - matrixCurvature P D E := by
  unfold matrixCurvature
  have htr : trace ((1 - P) * (D * E - E * D)) = -trace (P * (D * E - E * D)) := by
    rw [sub_mul, one_mul, trace_sub]
    have h0 : trace (D * E - E * D) = 0 := by
      rw [trace_sub, Matrix.trace_mul_comm D E, sub_self]
    rw [h0, zero_sub]
  rw [htr]
  ring

private theorem deriv_one_sub_lowerProjector_apply {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ}
    {x : ℝ} (hf : HasDerivAt f f' x) (i j : Fin 2) :
    deriv (fun t => (1 - lowerProjector (f t)) i j) x = - projectorDeriv f' i j := by
  have hP := GeometricFlux.Pauli.hasDerivAt_lowerProjector_apply hf i j
  have hfun : (fun t => (1 - lowerProjector (f t)) i j)
      = fun t => ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j) - lowerProjector (f t) i j := by
    funext t
    rw [Matrix.sub_apply]
  rw [hfun, deriv_const_sub]
  have hEq : deriv (fun t => lowerProjector (f t) i j) x = projectorDeriv f' i j := hP.deriv
  rw [hEq]

theorem spherical_curvature_complement_from_derivatives (θ φ : ℝ) :
    let V : Matrix (Fin 2) (Fin 2) ℂ := fun i j => deriv (fun t => (1 - lowerProjector (spherical t φ)) i j) θ
    let W : Matrix (Fin 2) (Fin 2) ℂ := fun i j => deriv (fun t => (1 - lowerProjector (spherical θ t)) i j) φ
    matrixCurvature (1 - lowerProjector (spherical θ φ)) V W = (complementCurvatureDensity θ : ℂ) := by
  dsimp only
  have hV : (fun i j => deriv (fun t => (1 - lowerProjector (spherical t φ)) i j) θ) =
      - projectorDeriv (sphericalTheta θ φ) := by
    ext i j
    rw [Matrix.neg_apply]
    exact deriv_one_sub_lowerProjector_apply
      (GeometricFlux.SphericalGeometry.hasDerivAt_spherical_coordinates_theta θ φ) i j
  have hφvec : sphericalPhi θ φ =
      WithLp.ofLp (GeometricFlux.SphericalGeometry.azimuthalTangent θ φ) := by
    funext i
    fin_cases i <;> simp [sphericalPhi,
      GeometricFlux.SphericalGeometry.azimuthalTangent, mul_neg, neg_mul]
  have hW : (fun i j => deriv (fun t => (1 - lowerProjector (spherical θ t)) i j) φ) =
      - projectorDeriv (sphericalPhi θ φ) := by
    ext i j
    rw [Matrix.neg_apply, hφvec]
    exact deriv_one_sub_lowerProjector_apply
      (GeometricFlux.SphericalGeometry.hasDerivAt_spherical_coordinates_phi θ φ) i j
  rw [hV, hW]
  have hneg : matrixCurvature (1 - lowerProjector (spherical θ φ))
      (-projectorDeriv (sphericalTheta θ φ)) (-projectorDeriv (sphericalPhi θ φ))
      = matrixCurvature (1 - lowerProjector (spherical θ φ))
        (projectorDeriv (sphericalTheta θ φ)) (projectorDeriv (sphericalPhi θ φ)) := by
    simp [matrixCurvature]
  rw [hneg, matrixCurvature_compl, spherical_curvature θ φ]
  unfold complementCurvatureDensity
  push_cast
  ring

private theorem sphericalFlux_neg (f : ℝ → ℝ) : sphericalFlux (-f) = - sphericalFlux f := by
  simp [sphericalFlux, Pi.neg_apply, intervalIntegral.integral_neg]

theorem sphericalFlux_complementCurvatureDensity :
    sphericalFlux complementCurvatureDensity = -(2 * Real.pi) := by
  have h : complementCurvatureDensity = -curvatureDensity := by
    funext θ
    rfl
  rw [h, sphericalFlux_neg, sphericalFlux_curvatureDensity]

theorem normalizedFlux_complementCurvatureDensity :
    normalizedFlux complementCurvatureDensity = -1 := by
  rw [normalizedFlux, sphericalFlux_complementCurvatureDensity]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp

/-- Concrete lower/complement normalized coordinate fluxes cancel; not an abstract Chern-class statement. -/
theorem total_chern_zero :
    normalizedFlux curvatureDensity + normalizedFlux complementCurvatureDensity = 0 := by
  rw [normalizedFlux_curvatureDensity, normalizedFlux_complementCurvatureDensity]
  norm_num


/-! ### 8. Coordinate-free intrinsic quantum geometric tensor -/

/-- Coordinate-free quantum geometric tensor `Q_P(V,W) = Tr(P V W)`. -/
def qgt {n : Type*} [Fintype n] (P V W : Matrix n n ℂ) : ℂ := trace (P * V * W)
/-- Real metric part `Re Q_P(V,W)` of the quantum geometric tensor. -/
def qgtMetric {n : Type*} [Fintype n] (P V W : Matrix n n ℂ) : ℝ := (qgt P V W).re
/-- Curvature part `2 Im Q_P(V,W)`; equals minus the projector curvature `i Tr(P[V,W])` on Hermitian tangents. -/
def qgtCurvature {n : Type*} [Fintype n] (P V W : Matrix n n ℂ) : ℝ := 2 * (qgt P V W).im

theorem qgt_curvature_sq_le {n : Type*} [Fintype n] {P V W : Matrix n n ℂ}
    (hP : IsStarProjection P) (hV : Vᴴ = V) (hW : Wᴴ = W) :
    qgtCurvature P V W ^ 2 ≤ 4 * (qgtMetric P V V * qgtMetric P W W - qgtMetric P V W ^ 2) :=
  GeometricFlux.QuantumGeometricTensor.qgt_curvature_sq_le hP hV hW

theorem qgt_rigidity {n : Type*} [Fintype n] {P V W : Matrix n n ℂ}
    (hP : IsStarProjection P) (hV : Vᴴ = V) (hW : Wᴴ = W) (h0 : qgtMetric P V V = 0) :
    qgtCurvature P V W = 0 :=
  GeometricFlux.QuantumGeometricTensor.qgt_rigidity hP hV hW h0

theorem qgt_unitary_conj {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : Uᴴ * U = 1) (P V W : Matrix n n ℂ) :
    qgt (U * P * Uᴴ) (U * V * Uᴴ) (U * W * Uᴴ) = qgt P V W :=
  GeometricFlux.QuantumGeometricTensor.qgt_unitary_conj hU P V W

theorem qgt_rankOne_fin2_saturation {P V W : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsStarProjection P) (hTr : trace P = 1) (hV : Vᴴ = V) (hW : Wᴴ = W)
    (hTV : P * V + V * P = V) (hTW : P * W + W * P = W) :
    4 * (qgtMetric P V V * qgtMetric P W W - qgtMetric P V W ^ 2) = qgtCurvature P V W ^ 2 :=
  GeometricFlux.QuantumGeometricTensor.qgt_rankOne_fin2_saturation hP hTr hV hW hTV hTW

theorem qgt_strict_pos_dim_three :
    ∃ (P V W : Matrix (Fin 3) (Fin 3) ℂ), IsStarProjection P ∧ trace P = 1 ∧ Vᴴ = V ∧ Wᴴ = W ∧
      P * V + V * P = V ∧ P * W + W * P = W ∧
      qgtCurvature P V W ^ 2 < 4 * (qgtMetric P V V * qgtMetric P W W - qgtMetric P V W ^ 2) :=
  GeometricFlux.QuantumGeometricTensor.qgt_strict_pos_dim_three

end

end GeometricFlux.Challenge
