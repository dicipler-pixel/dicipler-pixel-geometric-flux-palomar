module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# The exponential loop and its intrinsic winding number

Mathlib defines winding for loops in `AddCircle p`.  The canonical positive-period
loop is mapped to the complex exponential by `AddCircle.homeomorphCircle`.
-/

open unitInterval

namespace GeometricFlux

/-- The positively oriented loop of period `p`, based at zero. -/
noncomputable def exponentialLoop (p : ℝ) : Path (0 : AddCircle p) 0 :=
  AddCircle.zsmulLoop p 0 1

/-- The canonical exponential loop has intrinsic winding number one. -/
theorem windingNumber_exponentialLoop {p : ℝ} [Fact (0 < p)] :
    AddCircle.windingNumber (.of (.mk (exponentialLoop p))) = 1 := by
  exact AddCircle.windingNumber_zsmulLoop 0 1

/-- On the `2π`-periodic circle, the exponential loop is `Circle.exp (2πt)`. -/
theorem homeomorphCircle_exponentialLoop (t : I) :
    AddCircle.homeomorphCircle' (exponentialLoop (2 * Real.pi) t) =
      Circle.exp ((t : ℝ) * (2 * Real.pi)) := by
  rw [exponentialLoop, AddCircle.zsmulLoop_apply]
  convert AddCircle.homeomorphCircle'_apply_mk ((t : ℝ) * (2 * Real.pi)) using 1
  simp

/-- In complex coordinates, the same loop is `exp (2πt I)`. -/
theorem coe_homeomorphCircle_exponentialLoop (t : I) :
    (AddCircle.homeomorphCircle' (exponentialLoop (2 * Real.pi) t) : ℂ) =
      Complex.exp (((t : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) := by
  rw [homeomorphCircle_exponentialLoop, Circle.coe_exp]

end GeometricFlux
