import TargetLocalWard.Trace

/-! Smoothness of finite fundamental words in the ordered chart, proved entry by entry. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}
def Smooth (F : Frame N → SU2) : Prop :=
  ∀ i j, ContDiff ℝ 6 (fun x => (F x).val i j)

theorem Smooth.mul {F G : Frame N → SU2} (hf : Smooth F) (hg : Smooth G) :
    Smooth (fun x => F x * G x) := by
  intro i j
  change ContDiff ℝ 6 (fun x => ((F x).val * (G x).val) i j)
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hf _ _).mul (hg _ _)).add ((hf _ _).mul (hg _ _))

theorem Smooth.inv {F : Frame N → SU2} (hf : Smooth F) :
    Smooth (fun x => (F x)⁻¹) := by
  intro i j
  change ContDiff ℝ 6 (fun x => Complex.conjCLE ((F x).val j i))
  exact Complex.conjCLE.contDiff.comp (hf j i)

theorem Smooth.read {F : Frame N → SU2} (hf : Smooth F) :
    ContDiff ℝ 6 (fun x => deficit (F x)) := by
  simp only [deficit,trace_fin_two]
  exact contDiff_const.sub ((Complex.reCLM.contDiff.comp ((hf 0 0).add (hf 1 1))).div_const _)

theorem smooth_axis (a : Fin 3) (e : Edge N) :
    Smooth (fun x : Frame N => arc a (x a e)) := by
  intro i j
  simp only [arc,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have d : ContDiff ℝ 6 (fun x : Frame N => x a e) := by fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp d.cos).mul contDiff_const).add
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp d.sin)).mul contDiff_const)

theorem smooth_link (e : Edge N) : Smooth (fun x => links x e) :=
  ((smooth_axis 0 e).mul (smooth_axis 1 e)).mul (smooth_axis 2 e)

end
end TargetLocalWard

#print axioms TargetLocalWard.Smooth
#print axioms TargetLocalWard.Smooth.mul
#print axioms TargetLocalWard.Smooth.inv
#print axioms TargetLocalWard.Smooth.read
#print axioms TargetLocalWard.smooth_axis
#print axioms TargetLocalWard.smooth_link
