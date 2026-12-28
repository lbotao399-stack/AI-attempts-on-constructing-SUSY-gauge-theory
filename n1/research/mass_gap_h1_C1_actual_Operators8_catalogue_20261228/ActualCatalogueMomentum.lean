import XuGap.ActualCompactWardCatalogue
noncomputable section
open Set
open scoped ComplexConjugate
namespace XuGap
set_option maxHeartbeats 1500000
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {R:UnitResolution H} (F:ContinuumFields R ι)
omit [CompleteSpace H] in
theorem actualCatalogue_diffLadd (Q P A:Module.End ℂ R.smooth) (p:Bool):
    gradedDiff (Q+P) A p=gradedDiff Q A p+gradedDiff P A p:=by
  cases p <;> simp only [gradedDiff,oddDiff,Bool.false_eq_true,if_false,if_true,mul_add,add_mul] <;> abel
omit [CompleteSpace H] in
theorem actualCatalogue_diffLsmul (Q A:Module.End ℂ R.smooth) (c:ℂ) (p:Bool):
    gradedDiff (c • Q) A p=c • gradedDiff Q A p:=by
  cases p <;> simp [gradedDiff,oddDiff,mul_smul_comm,smul_mul_assoc,smul_add,smul_sub]
omit [CompleteSpace H] in
theorem actualMixedWard_even (Q P A:Module.End ℂ R.smooth) (p:Bool):
    gradedDiff Q (gradedDiff P A p) (!p)+gradedDiff P (gradedDiff Q A p) (!p)=
        oddDiff (Q*P+P*Q) A:=by
  cases p <;> simp only [gradedDiff,oddDiff,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,
    mul_add,add_mul,mul_sub,sub_mul] <;> noncomm_ring
theorem actualCatalogue_bispinorRow (K:ActualCompactWardCatalogue F) (a b:Fin 2)
    {O:Set Momentum} {p:Bool} {A:Module.End ℂ R.smooth} (hA:A∈actualLocalLinearRow F O p):
    oddDiff (bispinor F.susy.P a b) A∈actualLocalLinearRow F O p:=by
  have hq:=actualCatalogue_qRow F K a (actualCatalogue_barRow F K b hA)
  have hb:=actualCatalogue_barRow F K b (actualCatalogue_qRow F K a hA)
  have h:=Submodule.add_mem _ hq hb
  rw [actualMixedWard_even,F.susy.mixed] at h
  change gradedDiff ((2:ℂ) • bispinor F.susy.P a b) A false∈_ at h
  rw [actualCatalogue_diffLsmul] at h
  have hh:=Submodule.smul_mem (actualLocalLinearRow F O (!(!p))) (1/2:ℂ) h
  rw [smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul] at hh
  simpa only [Bool.not_not,gradedDiff,Bool.false_eq_true,if_false] using hh
theorem actualCatalogue_pRow (K:ActualCompactWardCatalogue F) (j:Fin 4)
    {O:Set Momentum} {p:Bool} {A:Module.End ℂ R.smooth} (hA:A∈actualLocalLinearRow F O p):
    oddDiff (F.susy.P j) A∈actualLocalLinearRow F O p:=by
  have h (a b:Fin 2):gradedDiff (bispinor F.susy.P a b) A false∈actualLocalLinearRow F O p:=
    actualCatalogue_bispinorRow F K a b hA
  have h00: gradedDiff (F.susy.P 0+F.susy.P 3) A false∈actualLocalLinearRow F O p:=h 0 0
  have h11: gradedDiff (F.susy.P 0-F.susy.P 3) A false∈actualLocalLinearRow F O p:=h 1 1
  have h01: gradedDiff (F.susy.P 1-Complex.I • F.susy.P 2) A false∈actualLocalLinearRow F O p:=h 0 1
  have h10: gradedDiff (F.susy.P 1+Complex.I • F.susy.P 2) A false∈actualLocalLinearRow F O p:=h 1 0
  have he (U V:Module.End ℂ R.smooth):gradedDiff (U-V) A false=
      gradedDiff U A false-gradedDiff V A false:=by
    unfold gradedDiff oddDiff
    simp only [Bool.false_eq_true,if_false,mul_sub,sub_mul]
    abel
  rw [actualCatalogue_diffLadd] at h00
  rw [he] at h11
  rw [he,actualCatalogue_diffLsmul] at h01
  rw [actualCatalogue_diffLadd,actualCatalogue_diffLsmul] at h10
  fin_cases j
  · have hh:=Submodule.smul_mem _ (1/2:ℂ) (Submodule.add_mem _ h00 h11)
    rw [show gradedDiff (F.susy.P 0) A false+gradedDiff (F.susy.P 3) A false+
      (gradedDiff (F.susy.P 0) A false-gradedDiff (F.susy.P 3) A false)=(2:ℂ) • gradedDiff (F.susy.P 0) A false by rw [two_smul];abel,
      smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul] at hh
    exact hh
  · have hh:=Submodule.smul_mem _ (1/2:ℂ) (Submodule.add_mem _ h10 h01)
    rw [show gradedDiff (F.susy.P 1) A false+Complex.I • gradedDiff (F.susy.P 2) A false+
      (gradedDiff (F.susy.P 1) A false-Complex.I • gradedDiff (F.susy.P 2) A false)=(2:ℂ) • gradedDiff (F.susy.P 1) A false by rw [two_smul];abel,
      smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul] at hh
    exact hh
  · have hh:=Submodule.smul_mem _ (-Complex.I/2:ℂ) (Submodule.sub_mem _ h10 h01)
    have heq:gradedDiff (F.susy.P 1) A false+Complex.I • gradedDiff (F.susy.P 2) A false-
      (gradedDiff (F.susy.P 1) A false-Complex.I • gradedDiff (F.susy.P 2) A false)=
      ((2:ℂ)*Complex.I) • gradedDiff (F.susy.P 2) A false:=by rw [mul_smul,two_smul];abel
    rw [heq,smul_smul,show (-Complex.I/2:ℂ)*(2*Complex.I)=1 by
      rw [div_mul_eq_mul_div,←mul_assoc,mul_comm (-Complex.I) 2,mul_assoc,neg_mul,Complex.I_mul_I,neg_neg];norm_num,one_smul] at hh
    exact hh
  · have hh:=Submodule.smul_mem _ (1/2:ℂ) (Submodule.sub_mem _ h00 h11)
    rw [show gradedDiff (F.susy.P 0) A false+gradedDiff (F.susy.P 3) A false-
      (gradedDiff (F.susy.P 0) A false-gradedDiff (F.susy.P 3) A false)=(2:ℂ) • gradedDiff (F.susy.P 3) A false by rw [two_smul];abel,
      smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul] at hh
    exact hh
#print axioms XuGap.actualCatalogue_diffLadd
#print axioms XuGap.actualCatalogue_diffLsmul
#print axioms XuGap.actualMixedWard_even
#print axioms XuGap.actualCatalogue_bispinorRow
#print axioms XuGap.actualCatalogue_pRow
end XuGap
