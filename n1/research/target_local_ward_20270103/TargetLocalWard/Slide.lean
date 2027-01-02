import TargetLocalWard.Based
import TargetLocalWard.Pull

/-! A gradient argument can be removed on either side, even for a based tensor if the two arguments use the same colour. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+} {ρ : Chart N}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P : Set (Edge N)} {f : GaugeField N → Y}
variable {o : Lattice N} {v : Line N}

theorem first_matched (h : BasedLaw ρ P o f) (hd : DifferentiableAt ℝ (readField ρ f) 0)
    (a : Fin 3) (hv : Matched P v) :
    fderiv ℝ (readField ρ f) 0 (axis a v) = 0 := by
  simpa only [sweep_eval,zero_smul,one_smul,zero_add,map_zero] using
    pull_one hd (sliding h a 0 hv) (0,1)

theorem right_axis (h : BasedLaw ρ P o f) (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    (a : Fin 3) (u : Line N) (hv : Matched P v) :
    hess (readField ρ f) (axis a u) (axis a v) = 0 := by
  simpa only [sweep_eval,zero_smul,one_smul,zero_add,add_zero,map_zero] using
    pull_two hd (sliding h a u hv) (1,0) (0,1)

theorem left_axis (h : BasedLaw ρ P o f) (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    (a : Fin 3) (u : Line N) (hv : Matched P v) :
    hess (readField ρ f) (axis a v) (axis a u) = 0 := by
  simpa only [sweep_eval,zero_smul,one_smul,zero_add,add_zero,map_zero,zero_apply] using
    pull_two hd (sliding h a u hv) (0,1) (1,0)

end
end TargetLocalWard

#print axioms TargetLocalWard.first_matched
#print axioms TargetLocalWard.right_axis
#print axioms TargetLocalWard.left_axis
