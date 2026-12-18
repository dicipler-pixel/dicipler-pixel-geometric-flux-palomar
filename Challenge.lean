module

public import Mathlib

/-!
# Geometric flux: the checked statement surface

All vector signs use the lower Pauli projector. `sphericalFlux` is coordinate
integration, not by itself an abstract Chern-class construction. The two bundle
constructors are definition holes; their coordinate-change formulas below are
part of the required specification. Every theorem is proved in `Solution.lean`.
-/

@[expose] public section

open Filter Matrix Complex
open scoped Topology ComplexConjugate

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
    VectorBundleCore 𝕜 B 𝕜 ι := sorry

/-- Clutching two trivial complex lines by a circle-valued transition. -/
noncomputable def twoOpenCircleBundle {B : Type*} [TopologicalSpace B]
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (g : B → Circle) (hg : ContinuousOn g (U ∩ V)) :
    VectorBundleCore ℂ B ℂ Bool := sorry

/-- Vectors used for the radial obstruction, with their Euclidean norm. -/
abbrev EuclideanVec3 := EuclideanSpace ℝ (Fin 3)

/-- The normalized projector, with `normalize 0 = 0` giving a conventional origin value. -/
def extendedProjector (n : EuclideanVec3) : Matrix (Fin 2) (Fin 2) ℂ :=
  lowerProjector (WithLp.ofLp (NormedSpace.normalize n))

/-- Spatial curvature assembled from genuine Fréchet derivatives. -/
def extendedCurvature (n a b : EuclideanVec3) : ℂ :=
  matrixCurvature (extendedProjector n)
    (fderiv ℝ extendedProjector n a) (fderiv ℝ extendedProjector n b)

/-! ### 1. General Pauli-projector curvature -/

theorem general_projector_curvature (n a b : Vec3) :
    matrixCurvature (lowerProjector n) (projectorDeriv a) (projectorDeriv b) =
      (((n ⬝ᵥ (a ⨯₃ b)) / 2 : ℝ) : ℂ) := by sorry

/-! ### 2. Spherical curvature and coordinate flux -/

theorem spherical_curvature (θ φ : ℝ) :
    matrixCurvature (lowerProjector (spherical θ φ))
      (projectorDeriv (sphericalTheta θ φ)) (projectorDeriv (sphericalPhi θ φ)) =
      (curvatureDensity θ : ℂ) := by sorry

theorem spherical_curvature_from_derivatives (θ φ : ℝ) :
    let V : Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => deriv (fun t => lowerProjector (spherical t φ) i j) θ
    let W : Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => deriv (fun t => lowerProjector (spherical θ t) i j) φ
    matrixCurvature (lowerProjector (spherical θ φ)) V W = (curvatureDensity θ : ℂ) := by
  sorry

@[simp] theorem sphericalFlux_curvatureDensity :
    sphericalFlux curvatureDensity = 2 * Real.pi := by sorry

@[simp] theorem normalizedFlux_curvatureDensity :
    normalizedFlux curvatureDensity = 1 := by sorry

/-! ### 3. Two charts, Berry gauge, and intrinsic winding -/

@[simp] theorem south_eq_transition_north (θ φ : ℝ) :
    south θ φ = transition φ • north θ φ := by sorry

/-- The northern section is a lower eigenvector of the Pauli matrix. -/
theorem sigma_mulVec_north (θ φ : ℝ) :
    sigma (spherical θ φ) *ᵥ north θ φ = -north θ φ := by sorry

/-- The southern section is a lower eigenvector of the Pauli matrix. -/
theorem sigma_mulVec_south (θ φ : ℝ) :
    sigma (spherical θ φ) *ᵥ south θ φ = -south θ φ := by sorry

/-- The northern section has squared component-sum norm one. -/
theorem north_normalized (θ φ : ℝ) :
    (∑ j, Complex.normSq (north θ φ j)) = 1 := by sorry

/-- The southern section has squared component-sum norm one. -/
theorem south_normalized (θ φ : ℝ) :
    (∑ j, Complex.normSq (south θ φ j)) = 1 := by sorry

theorem connection_north (θ φ : ℝ) :
    connection (north θ) φ = Real.sin (θ / 2) ^ 2 := by sorry

theorem connection_south (θ φ : ℝ) :
    connection (south θ) φ = -Real.cos (θ / 2) ^ 2 := by sorry

theorem connection_north_sub_south (θ φ : ℝ) :
    connection (north θ) φ - connection (south θ) φ = 1 := by sorry

theorem windingNumber_transitionAngleLoop {p : ℝ} [Fact (0 < p)] :
    AddCircle.windingNumber (.of (.mk (transitionAngleLoop p))) = 1 := by sorry

theorem homeomorphCircle_transitionAngleLoop (t : unitInterval) :
    AddCircle.homeomorphCircle' (transitionAngleLoop (2 * Real.pi) t) =
      Circle.exp ((t : ℝ) * (2 * Real.pi)) := by sorry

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
        coordChange i j x * v := by sorry

@[simp] theorem twoOpenCircleBundle_coordChange {B : Type*} [TopologicalSpace B]
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (g : B → Circle) (hg : ContinuousOn g (U ∩ V)) (x : B) (v : ℂ) :
    (twoOpenCircleBundle U V hU hV hUV g hg).coordChange false true x v =
      (g x : ℂ) * v := by sorry

theorem differentiable_idempotent_tangent
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
    {P : 𝕜 → A} {x : 𝕜} (hP : DifferentiableAt 𝕜 P x)
    (hId : ∀ᶠ y in 𝓝 x, IsIdempotentElem (P y)) :
    deriv P x * P x + P x * deriv P x = deriv P x := by sorry

theorem trace_eq_zero_of_idempotent_tangent
    {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {P D : Matrix n n R} (hP : IsIdempotentElem P) (hD : D * P + P * D = D) :
    trace D = 0 := by sorry

/-! ### 5. Degree `−2` radial scaling and the origin obstruction -/

theorem extendedCurvature_smul_of_pos {n a b : EuclideanVec3} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    extendedCurvature (r • n) a b = (r ^ 2 : ℝ)⁻¹ • extendedCurvature n a b := by sorry

theorem no_continuous_extendedProjector_extension :
    ¬ ∃ F : EuclideanVec3 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ n, n ≠ 0 → F n = extendedProjector n) ∧ ContinuousAt F 0 := by sorry

theorem not_continuousAt_extendedProjector_zero :
    ¬ ContinuousAt extendedProjector 0 := by sorry

end

end GeometricFlux.Challenge
