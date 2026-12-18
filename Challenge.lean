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

/-! ### 6. Structural curvature--winding correspondence, Stokes, gauge lift, and Cartan `dA = F` -/

local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
theorem structural_curvature_winding_correspondence (n : ℤ) (θ₀ : ℝ) :
    sphericalFlux (twistedCurvatureDensity n) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (connection (twistedNorth n θ₀) φ - connection (twistedSouth n θ₀) φ)) ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (connection (twistedNorth n θ₀) φ - connection (twistedSouth n θ₀) φ)) =
        2 * Real.pi *
          (AddCircle.windingNumber (.of (.mk (twistedTransitionAngleLoop n))) : ℝ) := by sorry
theorem normalizedFlux_twisted_eq_windingNumber (n : ℤ) (θ₀ : ℝ) :
    normalizedFlux (twistedCurvatureDensity n) =
      (AddCircle.windingNumber (.of (.mk (twistedTransitionAngleLoop n))) : ℝ) := by sorry
theorem structural_curvature_winding_correspondence_degree_one (θ₀ : ℝ) :
    sphericalFlux curvatureDensity =
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (connection (north θ₀) φ - connection (south θ₀) φ)) ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (connection (north θ₀) φ - connection (south θ₀) φ)) =
        2 * Real.pi *
          (AddCircle.windingNumber (.of (.mk (transitionAngleLoop (2 * Real.pi)))) : ℝ) := by sorry
theorem sphericalFlux_eq_equatorial_integral :
    sphericalFlux curvatureDensity =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (connection (north (Real.pi / 2)) φ - connection (south (Real.pi / 2)) φ) := by sorry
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
      2 * Real.pi * (AddCircle.windingNumber (.of (.mk γ)) : ℝ) := by sorry
theorem spherical_curvature_from_connection (θ φ : ℝ) :
    matrixCurvature (lowerProjector (spherical θ φ))
      (projectorDeriv (sphericalTheta θ φ)) (projectorDeriv (sphericalPhi θ φ)) =
      (coordinateCurvature north θ φ : ℂ) := by sorry

/-! ### 7. Pole obstruction, latitude-cut independence, and band-flux cancellation -/
def northCoefficient (θ : ℝ) : ℝ := (1 - Real.cos θ) / 2
def southCoefficient (θ : ℝ) : ℝ := -(1 + Real.cos θ) / 2
def complementCurvatureDensity (θ : ℝ) : ℝ := -curvatureDensity θ
/-- Azimuthal-ansatz scope: no everywhere differentiable polar primitive of curvatureDensity has equal pole values. -/
theorem no_global_regular_gauge : ¬ ∃ a : ℝ → ℝ, (∀ θ, HasDerivAt a (curvatureDensity θ) θ) ∧ a 0 = a Real.pi := by sorry
theorem flux_is_transition_jump (θ₀ : ℝ) : (∫ θ in (0 : ℝ)..θ₀, curvatureDensity θ) + (∫ θ in θ₀..Real.pi, curvatureDensity θ) = northCoefficient θ₀ - southCoefficient θ₀ := by sorry
theorem flux_one_at_every_cut (θ₀ : ℝ) : (∫ θ in (0 : ℝ)..θ₀, curvatureDensity θ) + (∫ θ in θ₀..Real.pi, curvatureDensity θ) = 1 := by sorry
theorem spherical_curvature_complement_from_derivatives (θ φ : ℝ) :
    let V : Matrix (Fin 2) (Fin 2) ℂ := fun i j => deriv (fun t => (1 - lowerProjector (spherical t φ)) i j) θ
    let W : Matrix (Fin 2) (Fin 2) ℂ := fun i j => deriv (fun t => (1 - lowerProjector (spherical θ t)) i j) φ
    matrixCurvature (1 - lowerProjector (spherical θ φ)) V W = (complementCurvatureDensity θ : ℂ) := by sorry
theorem sphericalFlux_complementCurvatureDensity : sphericalFlux complementCurvatureDensity = -(2 * Real.pi) := by sorry
theorem normalizedFlux_complementCurvatureDensity : normalizedFlux complementCurvatureDensity = -1 := by sorry
/-- Concrete lower/complement normalized coordinate fluxes cancel; not an abstract Chern-class statement. -/
theorem total_chern_zero : normalizedFlux curvatureDensity + normalizedFlux complementCurvatureDensity = 0 := by sorry

/-! ### 8. Coordinate-free intrinsic quantum geometric tensor -/
/-- Coordinate-free quantum geometric tensor `Q_P(V,W) = Tr(P V W)`. -/
def qgt {n : Type*} [Fintype n] (P V W : Matrix n n ℂ) : ℂ := trace (P * V * W)
/-- Real metric part `Re Q_P(V,W)` of the quantum geometric tensor. -/
def qgtMetric {n : Type*} [Fintype n] (P V W : Matrix n n ℂ) : ℝ := (qgt P V W).re
/-- Curvature part `2 Im Q_P(V,W)`; equals minus the projector curvature `i Tr(P[V,W])` on Hermitian tangents. -/
def qgtCurvature {n : Type*} [Fintype n] (P V W : Matrix n n ℂ) : ℝ := 2 * (qgt P V W).im
theorem qgt_curvature_sq_le {n : Type*} [Fintype n] {P V W : Matrix n n ℂ}
    (hP : IsStarProjection P) (hV : Vᴴ = V) (hW : Wᴴ = W) :
    qgtCurvature P V W ^ 2 ≤ 4 * (qgtMetric P V V * qgtMetric P W W - qgtMetric P V W ^ 2) := by sorry
theorem qgt_rigidity {n : Type*} [Fintype n] {P V W : Matrix n n ℂ}
    (hP : IsStarProjection P) (hV : Vᴴ = V) (hW : Wᴴ = W) (h0 : qgtMetric P V V = 0) :
    qgtCurvature P V W = 0 := by sorry
theorem qgt_unitary_conj {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : Uᴴ * U = 1) (P V W : Matrix n n ℂ) :
    qgt (U * P * Uᴴ) (U * V * Uᴴ) (U * W * Uᴴ) = qgt P V W := by sorry
theorem qgt_rankOne_fin2_saturation {P V W : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsStarProjection P) (hTr : trace P = 1) (hV : Vᴴ = V) (hW : Wᴴ = W)
    (hTV : P * V + V * P = V) (hTW : P * W + W * P = W) :
    4 * (qgtMetric P V V * qgtMetric P W W - qgtMetric P V W ^ 2) = qgtCurvature P V W ^ 2 := by sorry
theorem qgt_strict_pos_dim_three :
    ∃ (P V W : Matrix (Fin 3) (Fin 3) ℂ), IsStarProjection P ∧ trace P = 1 ∧ Vᴴ = V ∧ Wᴴ = W ∧
      P * V + V * P = V ∧ P * W + W * P = W ∧
      qgtCurvature P V W ^ 2 < 4 * (qgtMetric P V V * qgtMetric P W W - qgtMetric P V W ^ 2) := by sorry

end

end GeometricFlux.Challenge
