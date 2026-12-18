module

public import GeometricFlux.Pauli.Core
public import GeometricFlux.SphericalAnalysis

/-!
# Curvature of the lower Pauli projector in spherical coordinates

This file is the thin bridge between the canonical Pauli core and the canonical
Euclidean spherical frame.  It introduces no duplicate matrix or chart
definitions.
-/

@[expose] public section

open Matrix WithLp
open scoped Matrix Complex

namespace GeometricFlux.SphericalGeometry

noncomputable section

open GeometricFlux.Pauli

/-- The lower Pauli projector has spherical Berry curvature density `sin θ / 2`. -/
theorem spherical_curvature (θ φ : ℝ) :
    Complex.I * trace (lowerProjector (ofLp (spherical θ φ)) *
      (lowerProjectorDeriv (ofLp (polarTangent θ φ)) *
          lowerProjectorDeriv (ofLp (azimuthalTangent θ φ)) -
        lowerProjectorDeriv (ofLp (azimuthalTangent θ φ)) *
          lowerProjectorDeriv (ofLp (polarTangent θ φ)))) =
      (curvatureDensity θ : ℂ) := by
  rw [GeometricFlux.Pauli.curvature, spherical_coordinates_triple_product, curvatureDensity]

/-- Spherical curvature assembled from actual derivatives of complex matrix entries. -/
theorem spherical_curvature_from_deriv (θ φ : ℝ) :
    let V : Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => deriv (fun t => lowerProjector (ofLp (spherical t φ)) i j) θ
    let W : Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => deriv (fun t => lowerProjector (ofLp (spherical θ t)) i j) φ
    Complex.I * trace (lowerProjector (ofLp (spherical θ φ)) * (V * W - W * V)) =
      (curvatureDensity θ : ℂ) := by
  have hθ : (fun i j => deriv (fun t => lowerProjector (ofLp (spherical t φ)) i j) θ) =
      lowerProjectorDeriv (ofLp (polarTangent θ φ)) := by
    ext i j
    exact (hasDerivAt_lowerProjector_apply
      (hasDerivAt_spherical_coordinates_theta θ φ) i j).deriv
  have hφ : (fun i j => deriv (fun t => lowerProjector (ofLp (spherical θ t)) i j) φ) =
      lowerProjectorDeriv (ofLp (azimuthalTangent θ φ)) := by
    ext i j
    exact (hasDerivAt_lowerProjector_apply
      (hasDerivAt_spherical_coordinates_phi θ φ) i j).deriv
  dsimp only
  rw [hθ, hφ]
  exact spherical_curvature θ φ

end

end GeometricFlux.SphericalGeometry
