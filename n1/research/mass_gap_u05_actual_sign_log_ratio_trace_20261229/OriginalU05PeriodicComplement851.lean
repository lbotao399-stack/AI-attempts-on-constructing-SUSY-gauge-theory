import XuGap.OriginalU05CurrentFluxTrace851
open BigOperators Finset
namespace XuGap.NativeSchwartz
theorem originalU05PeriodicComplement851 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} (J : Finset ι)
    (t : E) (m r V : ℝ) (χ : ι → ℝ) (wP wComp wA : ι → E)
    (hχ : ∑ j ∈ J, χ j = V)
    (hComp : ∀ j ∈ J, wComp j = 0)
    (hDeriv : ∀ j ∈ J, wP j = -wComp j)
    (hA : ∀ j ∈ J, wA j = (m*χ j) • t) :
    (∑ j ∈ J, (wP j-r • wA j)) = (-r*m*V) • t := by
  calc
    _ = ∑ j ∈ J, (-r*m*χ j) • t := by
      apply sum_congr rfl
      intro j hj
      rw [hDeriv j hj,hComp j hj,hA j hj,neg_zero,zero_sub,smul_smul,←neg_smul]
      congr 1
      ring
    _ = (∑ j ∈ J, (-r*m*χ j)) • t := by rw [sum_smul]
    _ = (-r*m*V) • t := by rw [←mul_sum,hχ]
#print axioms originalU05PeriodicComplement851
end XuGap.NativeSchwartz
