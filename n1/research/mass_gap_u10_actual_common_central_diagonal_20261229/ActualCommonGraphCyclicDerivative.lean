import XuGap.ActualCommonGraphCyclicExp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
noncomputable section
open NormedSpace Filter Topology Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

theorem actualGroundExp_slope (A:H→L[ℂ]H):
    Tendsto (fun t:ℝ=>t⁻¹•(actualGroundExp A t-1)) (𝓝[≠] 0)
      (𝓝 (Complex.I•A)):=by
  have h:=hasDerivAt_exp_smul_const (𝕂:=ℝ) (Complex.I•A) 0
  simp only [zero_smul,exp_zero,one_mul] at h
  have ht:=h.tendsto_slope_zero
  simpa only [zero_add,zero_smul,exp_zero,actualGroundExp] using ht

include hDense hGround hTrans in
theorem actualCommonGraphVacuum_selfadjoint (A:H→L[ℂ]H)
    (hA:IsSelfAdjoint A) (hAE:Commute A (S.cut 0))
    (hAC:∀ l:List (ActualGroundAtom F),Commute A (actualGroundAtomCorner l)):
    A F.vacuum∈(actualCommonGraphVacuum F).topologicalClosure:=by
  let D:=actualCommonGraphVacuum F
  have h:=((ContinuousLinearMap.apply ℂ H (F.vacuum:H)).continuous.tendsto (Complex.I•A)).comp
    (actualGroundExp_slope A)
  have ht:Tendsto (fun t:ℝ=>t⁻¹•(actualGroundExp A t F.vacuum-F.vacuum)) (𝓝[≠] 0)
      (𝓝 (Complex.I•A F.vacuum)):=h
  have hm:Complex.I•A F.vacuum∈D.topologicalClosure:=by
    apply D.isClosed_topologicalClosure.mem_of_tendsto ht
    exact Eventually.of_forall fun t=> D.le_topologicalClosure
      (D.smul_mem ((t⁻¹:ℝ):ℂ) (D.sub_mem (actualCommonGraphVacuum_exp hDense hGround hTrans A t hA hAE hAC)
        actualCommonGraphVacuum_one))
  have he:(-Complex.I)•(Complex.I•A F.vacuum)=A F.vacuum:=by
    rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  exact he ▸ D.topologicalClosure.smul_mem (-Complex.I) hm

#print axioms XuGap.actualGroundExp_slope
#print axioms XuGap.actualCommonGraphVacuum_selfadjoint
end XuGap
