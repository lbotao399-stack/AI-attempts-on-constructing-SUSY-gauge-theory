import XuGap.OriginalU06PhysicalHeatAdjointSource851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped InnerProductSpace BigOperators
variable {H ι J:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι) (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
include hM hLin in
theorem originalU06PhysicalBasisLinear851 (i:ι) (t:ℝ) (ht:0<t):
    ∃ A:Finset J,∃ c:J→ℂ,(M i).matrix t=∑ j∈A,c j•(M (b j)).matrix t:=by
  obtain ⟨A,c,he⟩:=hLin i
  refine ⟨A,c,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [←originalU06Origin_heat851 (M i) ht u v,←originalU06Read_zero851 (M i),
    originalU06PhysicalPointRead851 F M hM,he]
  simp only [ContinuousLinearMap.sum_apply,inner_sum,ContinuousLinearMap.smul_apply,inner_smul_right]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←originalU06Origin_heat851 (M (b j)) ht u v,←originalU06Read_zero851 (M (b j)),
    originalU06PhysicalPointRead851 F M hM]
#print axioms originalU06PhysicalBasisLinear851
end
end XuGap.NativeSchwartz
