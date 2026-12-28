import XuGap.ActualConjugateSpaceTest
import XuGap.ActualFreePointWard
noncomputable section
open Set MeasureTheory
open scoped SchwartzMap ComplexConjugate InnerProductSpace
namespace XuGap
def actualChartReal (f:SpaceTest):SpaceTest:=(1/2:ℂ) • (f+actualConjugateSpaceTest f)
def actualChartImag (f:SpaceTest):SpaceTest:=(-Complex.I/2:ℂ) • (f-actualConjugateSpaceTest f)
theorem actualChartReal_real (f:SpaceTest) (x:Momentum):conj (actualChartReal f x)=actualChartReal f x:=by
  change conj ((1/2:ℂ)*(f x+conj (f x)))=(1/2:ℂ)*(f x+conj (f x))
  have hc : conj (1/2:ℂ) = (1/2:ℂ) := by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num, Complex.conj_ofReal]
  simp only [map_mul,map_add,Complex.conj_conj,hc]
  ring
theorem actualChartImag_real (f:SpaceTest) (x:Momentum):conj (actualChartImag f x)=actualChartImag f x:=by
  change conj ((-Complex.I/2:ℂ)*(f x-conj (f x)))=(-Complex.I/2:ℂ)*(f x-conj (f x))
  have hc0 : conj (1/2:ℂ)=(1/2:ℂ) := by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num, Complex.conj_ofReal]
  have hc : conj (-Complex.I/2:ℂ) = Complex.I/2 := by
    calc
      _ = conj ((-Complex.I)*(1/2:ℂ)) := congrArg conj (by ring)
      _ = conj (-Complex.I)*conj (1/2:ℂ) := map_mul _ _ _
      _ = Complex.I/2 := by simp only [map_neg,Complex.conj_I,neg_neg,hc0]; ring
  simp only [map_mul,map_sub,Complex.conj_conj,hc]
  ring
theorem actualChartRealImag_eq (f:SpaceTest):actualChartReal f+Complex.I • actualChartImag f=f:=by
  ext x
  simp only [actualChartReal,actualChartImag,SchwartzMap.add_apply,SchwartzMap.sub_apply,
    SchwartzMap.smul_apply,smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring
theorem actualChartReal_compact (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)):
    HasCompactSupport (⇑(actualChartReal f):Momentum→ℂ):=by
  have hcf:HasCompactSupport (⇑(actualConjugateSpaceTest f):Momentum→ℂ):=by
    rw [HasCompactSupport,actualConjugateSpaceTest_tsupport]
    exact hf
  change HasCompactSupport ((fun _ : Momentum => (1/2:ℂ)) • (⇑f+⇑(actualConjugateSpaceTest f)))
  exact (hf.add hcf).smul_left
theorem actualChartImag_compact (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)):
    HasCompactSupport (⇑(actualChartImag f):Momentum→ℂ):=by
  have hcf:HasCompactSupport (⇑(actualConjugateSpaceTest f):Momentum→ℂ):=by
    rw [HasCompactSupport,actualConjugateSpaceTest_tsupport]
    exact hf
  change HasCompactSupport ((fun _ : Momentum => (-Complex.I/2:ℂ)) • (⇑f-⇑(actualConjugateSpaceTest f)))
  have hn : HasCompactSupport ((fun _ : Momentum => (-1:ℂ)) • (⇑(actualConjugateSpaceTest f):Momentum→ℂ)) := hcf.smul_left
  have ha : HasCompactSupport ((fun _ : Momentum => (-Complex.I/2:ℂ)) • (⇑f + (fun _ : Momentum => (-1:ℂ)) • ⇑(actualConjugateSpaceTest f))) := (hf.add hn).smul_left
  convert ha using 1
  funext x
  simp [sub_eq_add_neg]
theorem actualChartImag_zero (f:SpaceTest) (hf:∀ x,conj (f x)=f x):actualChartImag f=0:=by
  ext x
  simp only [actualChartImag,SchwartzMap.smul_apply,SchwartzMap.sub_apply,actualConjugateSpaceTest_apply,
    ←starRingEnd_apply,hf,sub_self,smul_zero,SchwartzMap.zero_apply]
def actualRealCompactTestZero:OriginalRealCompactTest:=⟨0,by change HasCompactSupport (fun _ : Momentum => (0:ℂ)); simp [HasCompactSupport,tsupport],by simp⟩
noncomputable def actualChartTest (f:SpaceTest):OriginalRealCompactTest×OriginalRealCompactTest:=by
  classical
  exact if hf:HasCompactSupport (⇑f:Momentum→ℂ) then
    (⟨actualChartReal f,actualChartReal_compact f hf,actualChartReal_real f⟩,
      ⟨actualChartImag f,actualChartImag_compact f hf,actualChartImag_real f⟩)
    else (actualRealCompactTestZero,actualRealCompactTestZero)
theorem actualChartTest_eq (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)):
    (actualChartTest f).1.val=actualChartReal f ∧
      (actualChartTest f).2.val=actualChartImag f:=by
  simp [actualChartTest,hf]
theorem actualChartTest_imagZero (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ))
    (hr:∀ x,conj (f x)=f x):(actualChartTest f).2=actualRealCompactTestZero:=by
  apply Subtype.ext
  rw [(actualChartTest_eq f hf).2,actualChartImag_zero f hr]
  rfl
#print axioms XuGap.actualChartReal_real
#print axioms XuGap.actualChartImag_real
#print axioms XuGap.actualChartRealImag_eq
#print axioms XuGap.actualChartReal_compact
#print axioms XuGap.actualChartImag_compact
#print axioms XuGap.actualChartImag_zero
#print axioms XuGap.actualChartTest_eq
#print axioms XuGap.actualChartTest_imagZero
end XuGap
