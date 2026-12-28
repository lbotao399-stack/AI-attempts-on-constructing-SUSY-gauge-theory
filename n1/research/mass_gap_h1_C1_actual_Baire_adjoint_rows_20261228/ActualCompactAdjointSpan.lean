import XuGap.ActualCompactAdjointRow
import XuGap.ActualOriginalLocalLinearWard
noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {R:UnitResolution H} (F:ContinuumFields R ι)
theorem actualLocalRow_formalAdj {O:Set Momentum} {p:Bool}
    {A:Module.End ℂ R.smooth} (hA:A∈actualLocalLinearRow F O p):
    ∃ B∈actualLocalLinearRow F O p,∀ u v:R.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ:=by
  classical
  induction hA using Submodule.span_induction with
  | mem A h =>
    obtain ⟨i,f,hf,hfs,hp,rfl⟩:=h
    refine ⟨(F.smear i f).back,?_,(F.smear i f).formal⟩
    rw [actualCompactSmear_back F i f hf]
    exact Submodule.subset_span ⟨F.conjugate i,actualCompConjugated f,by unfold HasCompactSupport; rwa [actualConjugated_support],
      by rwa [actualConjugated_support],(F.same i).trans hp,rfl⟩
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add A C hA hC hAi hCi =>
    obtain ⟨B,hB,hBF⟩:=hAi
    obtain ⟨D,hD,hDF⟩:=hCi
    refine ⟨B+D,Submodule.add_mem _ hB hD,fun u v=>?_⟩
    simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_left,inner_add_right,hBF,hDF]
  | smul c A hA hAi =>
    obtain ⟨B,hB,hBF⟩:=hAi
    refine ⟨conj c • B,Submodule.smul_mem _ _ hB,fun u v=>?_⟩
    simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_left,inner_smul_right,hBF]
theorem actualLocalRow_givenAdj {O:Set Momentum} {p:Bool}
    {A G:Module.End ℂ R.smooth} (hA:A∈actualLocalLinearRow F O p)
    (hG:∀ u v:R.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(G v:H)⟫_ℂ):
    G∈actualLocalLinearRow F O p:=by
  obtain ⟨B,hB,hBF⟩:=actualLocalRow_formalAdj F hA
  have he:G=B:=by
    ext v
    apply sub_eq_zero.mp
    apply R.dense.eq_zero_of_inner_right (𝕜:=ℂ)
    intro u
    rw [inner_sub_right,←hG,←hBF,sub_self]
  rwa [he]
#print axioms XuGap.actualLocalRow_formalAdj
#print axioms XuGap.actualLocalRow_givenAdj
end XuGap
