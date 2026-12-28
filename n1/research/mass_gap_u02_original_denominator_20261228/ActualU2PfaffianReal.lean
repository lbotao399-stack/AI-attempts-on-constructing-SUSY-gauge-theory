import XuGap.ActualU2PfaffianBinomial
import XuGap.ActualU1SourceWellDefinedU01
import Mathlib.Topology.Order.IntermediateValue
namespace XuGap.ActualU2PfaffianReal
noncomputable section
open scoped BigOperators Matrix
open ActualFiniteSU2OverlapU01 ActualU2PfaffianCongruence ActualU2PfaffianBinomial

/-- Real-conjugation commutes with the actual ordered finite polynomial. -/
theorem actual_pf_conjugate (r:ℕ) (A:Matrix (Fin (r*2)) (Fin (r*2)) ℂ) :
    star (pfaffianOrdered (r*2) A)=pfaffianOrdered (r*2) (A.map star) := by
  by_cases hr:r=0
  · subst r
    simp [pfaffianOrdered,orderedWord]
  have hn:r*2≠0 := by omega
  unfold pfaffianOrdered orderedWord
  rw [dif_neg hn,dif_neg hn,if_pos (by omega : 0≤r*2 ∧ (r*2-0)%2=0),if_pos (by omega : 0≤r*2 ∧ (r*2-0)%2=0)]
  simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one,star_div₀,star_sum,star_mul,star_prod,
    star_pow,star_natCast,star_intCast,Matrix.map_apply]
  rw [show star (2:ℂ)=2 by norm_num]
  congr 1
  · apply Finset.sum_congr rfl
    intro π _
    exact mul_comm _ _
  · exact mul_comm _ _

theorem actual_pf_reality_from_congruence (r:ℕ) (A J:Matrix (Fin (r*2)) (Fin (r*2)) ℂ)
    (hJ:J.det=1) (h:A.map star=Jᵀ*A*J) : star (pfaffianOrdered (r*2) A)=pfaffianOrdered (r*2) A := by
  rw [actual_pf_conjugate,h,actual_ordered_pf_congr,hJ,one_mul]

/-- Positivity on one genuine real fixed-mass parameter segment: the
polynomial cannot cross zero.  This is not a lower bound uniform in cutoff. -/
theorem real_interval_positive (f:ℝ→ℝ) (hf:Continuous f) (h1:0<f 1)
    (hn:∀ m,0<m→m≤1→f m≠0) (m:ℝ) (hm:0<m) (hm1:m≤1) : 0<f m := by
  by_contra hbad
  have hmem : (0:ℝ) ∈ Set.Icc (f m) (f 1) := ⟨le_of_not_gt hbad,h1.le⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hm1 hf.continuousOn hmem
  exact hn t (hm.trans_le ht.1) ht.2 hft

#print axioms actual_pf_conjugate
#print axioms actual_pf_reality_from_congruence
#print axioms real_interval_positive
end
end XuGap.ActualU2PfaffianReal
