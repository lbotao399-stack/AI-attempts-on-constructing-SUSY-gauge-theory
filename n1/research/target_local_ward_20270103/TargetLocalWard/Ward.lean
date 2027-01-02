import TargetLocalWard.Slide
import TargetLocalWard.Conjugation

/-! Vanishing in all three colour coordinates, with no condition away from the patch. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+} {ρ : Chart N}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P : Set (Edge N)} {f : GaugeField N → Y}
def OnGradient (P : Set (Edge N)) (x : Frame N) : Prop := ∀ a, Matched P (x a)

theorem based_first {o : Lattice N} (h : BasedLaw ρ P o f)
    (hd : DifferentiableAt ℝ (readField ρ f) 0)
    {x : Frame N} (hx : OnGradient P x) :
    fderiv ℝ (readField ρ f) 0 x = 0 := by
  rw [← sum_axis x,map_sum]
  exact Finset.sum_eq_zero fun a _ => first_matched h hd a (hx a)

theorem ward_right (h : PatchLaw ρ P f) (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    (x : Frame N) {y : Frame N} (hy : OnGradient P y) :
    hess (readField ρ f) x y = 0 := by
  rw [← sum_axis y,map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← sum_axis x,map_sum,sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases he : a = b
  · subst a
    exact right_axis (based (o:=0) h) hd _ _ (hy b)
  · exact off_diagonal h hd he _ _

theorem ward_left (h : PatchLaw ρ P f) (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    {x : Frame N} (hx : OnGradient P x) (y : Frame N) :
    hess (readField ρ f) x y = 0 := by
  rw [← sum_axis x,map_sum,sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← sum_axis y,map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases he : a = b
  · subst b
    exact left_axis (based (o:=0) h) hd _ _ (hx a)
  · exact off_diagonal h hd he _ _

end
end TargetLocalWard

#print axioms TargetLocalWard.OnGradient
#print axioms TargetLocalWard.based_first
#print axioms TargetLocalWard.ward_right
#print axioms TargetLocalWard.ward_left
