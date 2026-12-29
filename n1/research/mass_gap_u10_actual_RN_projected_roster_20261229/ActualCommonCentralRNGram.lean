import XuGap.ActualCommonCentralRNRead
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)

/-- Complex Gram density by polarization of the actual same-center
positive vector measures. No separate complex measure is selected. -/
def actualCommonCentralRNGram (u v:H) (l:Λ):ℂ:=
  (1/4:ℂ)*((actualCommonCentralRN p P (u+v) l:ℂ)-
    (actualCommonCentralRN p P (u-v) l:ℂ)+
    ((actualCommonCentralRN p P (u-Complex.I • v) l:ℂ)-
    (actualCommonCentralRN p P (u+Complex.I • v) l:ℂ))*Complex.I)

theorem actualCommonCentralRNGram_integrable (u v:H):
    Integrable (actualCommonCentralRNGram p P u v) (actualCommonCenterMeasure p P):=by
  unfold actualCommonCentralRNGram
  have hi (x:H):Integrable (fun l=>(actualCommonCentralRN p P x l:ℂ)) (actualCommonCenterMeasure p P):=
    (actualCommonCentralRN_integrable p P x).ofReal
  exact (((hi (u+v)).sub (hi (u-v))).add
     (((hi (u-Complex.I • v)).sub (hi (u+Complex.I • v))).mul_const Complex.I)).const_mul _

variable (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include hDense hGround hTrans in
theorem actualCommonCentralRNGram_read (u v:H) (A:Set Λ) (hA:MeasurableSet A):
    ∫ l in A,actualCommonCentralRNGram p P u v l ∂actualCommonCenterMeasure p P=
      ⟪p A u,p A v⟫_ℂ:=by
  unfold actualCommonCentralRNGram
  have hi (x:H):IntegrableOn (fun l=>(actualCommonCentralRN p P x l:ℂ)) A (actualCommonCenterMeasure p P):=
    ((actualCommonCentralRN_integrable p P x).ofReal).integrableOn
  have hadd:=integral_add ((hi (u+v)).sub (hi (u-v)))
    (((hi (u-Complex.I • v)).sub (hi (u+Complex.I • v))).mul_const Complex.I)
  simp only [Pi.sub_apply] at hadd
  rw [integral_const_mul,hadd,integral_mul_const]
  rw [integral_sub (hi (u+v)) (hi (u-v)),integral_sub (hi (u-Complex.I • v)) (hi (u+Complex.I • v))]
  simp only [integral_complex_ofReal,actualCommonCentralRN_read p P hDense hGround hTrans _ A hA,
    map_add,map_sub,map_smul,Complex.ofReal_pow]
  rw [inner_eq_sum_norm_sq_div_four]
  rw [show (RCLike.I : ℂ)=Complex.I from rfl]
  let a:ℂ:=‖p A u+p A v‖^2
  let b:ℂ:=‖p A u-p A v‖^2
  let c:ℂ:=‖p A u-Complex.I • p A v‖^2
  let d:ℂ:=‖p A u+Complex.I • p A v‖^2
  change (1/4:ℂ)*(a-b+(c-d)*Complex.I)=(a-b+(c-d)*Complex.I)/4
  ring

#print axioms XuGap.actualCommonCentralRNGram_integrable
#print axioms XuGap.actualCommonCentralRNGram_read
end XuGap
