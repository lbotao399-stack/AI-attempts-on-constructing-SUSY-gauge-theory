import MassLift.Lifted
import MassLift.Quadratic

/-! Reflection at zero from the microscopic symmetry and the grid-link form at each period. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

/-- No translation across an antiperiodic seam is made inside the
formula for wordVal. Every such evaluation is on the lift. -/
def FixedReflection (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, BoxControl D i ∧ ∃ Z, Lifted D i Z ∧ LinkForm D i Z

theorem reflection_of_link (h : FixedReflection D) (u : testLinear D.z) :
    ReflectionPositive D := by
  filter_upwards [h] with i hi μ δ hδ n w hw c
  obtain ⟨b,Z,lifted,link⟩ := hi
  let A := fun (N : ℕ) (j k : Fin n) =>
    Z N ((reflW D.θ μ (w j) ++ w k).map (shiftM (plane D μ)))
  let B := fun (N : ℕ) (j k : Fin n) =>
    wordVal D.R D.z i N (reflW D.θ μ (w j) ++ w k)
  have e : ∀ j k, Tendsto (fun N => A N j k - B N j k) atTop (𝓝 0) := by
    intro j k
    obtain ⟨hin,sep⟩ := joined_half (D := D) (μ := μ) (i := i) hδ
      (show upperHalf D i μ δ (w j) from hw j) (show upperHalf D i μ δ (w k) from hw k)
    exact lifted_compare u lifted b hδ hin sep (plane D μ)
  exact (link μ δ hδ n w hw c).stable (form_error e c)

#print axioms MassLift.FixedReflection
#print axioms MassLift.reflection_of_link

end MassLift
end
