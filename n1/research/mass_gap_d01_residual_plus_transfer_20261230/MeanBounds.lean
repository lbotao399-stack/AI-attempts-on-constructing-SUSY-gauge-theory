import MassLift.Recenter
import LatticeDag.Seam

/-! Reduce the three estimates to true mean values, also at vanishing vacuum integral. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
open LatticeDag.FieldNodes

/-- The definition of the expectation uses totalized division.
The singleton word then vanishes even on a zero denominator. -/
theorem mean_local (D : Notes tr) : ScalarCentred D.mean := by
  intro V _ ρ
  refine ⟨0,0,Eventually.of_forall fun i => Eventually.of_forall fun N f _ _ => ?_⟩
  change ‖wordVal D.R (mean D.R) i N [(V, f)]‖ ≤ 0
  by_cases h : vac (massless tr) i N = 0
  · unfold vac at h
    simp only [wordVal,expect,h,div_zero,norm_zero,le_refl]
  rw [wordVal_single D.R _ h]
  simp only [mean,sub_self,norm_zero,le_refl]

theorem linear_mean (R : Renormalization tr) : testLinear (mean R) := by
  intro i N V
  constructor
  · intro f g
    change expect _ _ (R.smear i N V (f+g)) = _
    rw [Compact.smear_add_right,Compact.expect_add _ _
      (Compact.good_smear R i N V f) (Compact.good_smear R i N V g)]
    rfl
  · intro c f
    change expect _ _ (R.smear i N V (c • f)) = _
    rw [Compact.smear_smul_right,Compact.expect_smul]
    rfl

theorem zero_conventions (h : Conventions D) : Conventions D.raw := by
  refine ⟨h.span,h.theta_theta,h.orbit,?_,?_⟩
  · intro V hV
    obtain ⟨p,hp,-⟩ := h.parity V hV
    exact ⟨p,hp,fun _ _ _ _ => rfl⟩
  · intro i N V
    exact ⟨fun _ _ => (zero_add (0 : ℂ)).symm,fun c _ => (smul_zero c).symm⟩

theorem raw_grid (h : Conventions D) (s : SeamTranslation D.raw) : GridTranslation D.raw :=
  gridTranslation_of_seam (zero_conventions h) s

theorem at_mean (g : Grid D) (u : testLinear D.z)
    (a : ScalarTranslation D) (b : ScalarCentred D) (t : GridTranslation D.raw) :
    (FilledCells D ↔ FilledCells D.mean) ∧ (ManyFields D ↔ ManyFields D.mean) :=
  scalar_invariance (z := mean D.R) g u (linear_mean D.R) a (scalarTranslation_mean t)
    b (mean_local D)

#print axioms MassLift.mean_local
#print axioms MassLift.linear_mean
#print axioms MassLift.zero_conventions
#print axioms MassLift.raw_grid
#print axioms MassLift.at_mean

end MassLift
end
