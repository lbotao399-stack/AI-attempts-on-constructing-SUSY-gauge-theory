import TargetContactJets.Support

/-! An affine slice fixes the anchor. Its linear part is the identity on every coordinate used by the differential operator. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open Step16Joint
variable {n : ℕ}
def moving (n : ℕ) : Local n →L[ℝ] Local n :=
  LinearMap.toContinuousLinearMap {
    toFun y := y - together n (anchor n y)
    map_add' := by
      intro x y
      change x+y - (together n (anchor n x)+together n (anchor n y)) =
        (x - together n (anchor n x)) + (y - together n (anchor n y))
      abel
    map_smul' := by
      intro t x
      exact (smul_sub t x (together n (anchor n x))).symm }

theorem anchor_axis (j : Fin (4*n)) : anchor n (unitAxis (liftIndex j)) = 0 := by
  ext μ
  simp [anchor,positionBlock,unitAxis,liftIndex]

theorem moving_axis (j : Fin (4*n)) :
    moving n (unitAxis (liftIndex j)) = unitAxis (liftIndex j) := by
  change unitAxis (liftIndex j) - together n (anchor n (unitAxis (liftIndex j))) = _
  rw [anchor_axis,show together n 0 = 0 from rfl,sub_zero]

theorem anchor_fixed (x : Chart 4) (y : Local n) :
    anchor n (together n x + moving n y) = x := by
  change anchor n (together n x) + (anchor n y - anchor n (together n (anchor n y))) = x
  rw [anchor_project,anchor_project,sub_self,add_zero]

def slice (x : Chart 4) (f : Local n → ℂ) (y : Local n) :=
  f (together n x + moving n y)

theorem on_slice {k : ℕ} (a : Fin k → Fin (4*n)) (x : Chart 4)
    {f : Local n → ℂ} (s : ContDiff ℝ ∞ f) :
    iteratedFDeriv ℝ k (slice x f) 0 (fun j => unitAxis (liftIndex (a j))) =
      iteratedFDeriv ℝ k f (together n x) (fun j => unitAxis (liftIndex (a j))) := by
  have v : ContDiff ℝ k (fun y => f (together n x + y)) :=
    (contDiff_infty.mp s k).comp (contDiff_const.add contDiff_id)
  rw [show slice x f = (fun y => f (together n x + y)) ∘ moving n from rfl,
    (moving n).iteratedFDeriv_comp_right v _ le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [iteratedFDeriv_comp_add_left,map_zero,add_zero,moving_axis]

end
end TargetContactJets

#print axioms TargetContactJets.moving
#print axioms TargetContactJets.anchor_axis
#print axioms TargetContactJets.moving_axis
#print axioms TargetContactJets.anchor_fixed
#print axioms TargetContactJets.slice
#print axioms TargetContactJets.on_slice
