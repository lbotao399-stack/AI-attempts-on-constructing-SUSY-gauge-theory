import XuGap.WilsonWord
noncomputable section
open MeasureTheory Set Filter Topology
namespace XuGap
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
 (A:WilsonWord E) (F:FinitePart)
def actualWilsonCorrected (t:ℝ):E:=
    (∫ u in (0:ℝ)..t,A.field u)-
      ∑ i,(∫ u in (0:ℝ)..t,A.c i u) • A.O i+
      ∑ i,F.value (fun t=>∫ u in (0:ℝ)..t,A.c i u) • A.O i
theorem actualWilsonCorrected_expansion {t:ℝ} (ht:0≤t):
    actualWilsonCorrected A F t=
      (∫ u in (0:ℝ)..t,A.R u)+
      ∑ i,F.value (fun t=>∫ u in (0:ℝ)..t,A.c i u) • A.O i:=by
  unfold actualWilsonCorrected
  rw [A.integral_expansion ht]
  abel
theorem actualWilsonCorrected_tail {t:ℝ} (ht:0≤t):
    actualWilsonCorrected A F t-A.integrated F= -(∫ u in Ioi t,A.R u):=by
  rw [actualWilsonCorrected_expansion A F ht,WilsonWord.integrated]
  have hset:Ioc (0:ℝ) t∪Ioi t=Ioi (0:ℝ):=by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact ht.trans_lt h
    · intro h
      rcases le_or_gt x t with hh|hh
      · exact Or.inl ⟨h,hh⟩
      · exact Or.inr hh
  have hd:Disjoint (Ioc (0:ℝ) t) (Ioi t):=by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact not_lt_of_ge hx.2 hx'
  have hI:IntegrableOn A.R (Ioc 0 t) volume:=(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (A.local_R t ht)
  have hI':IntegrableOn A.R (Ioi t) volume:=A.integrable.mono_set (Ioi_subset_Ioi ht)
  have he:(∫ u in Ioi (0:ℝ),A.R u)=(∫ u in Ioc (0:ℝ) t,A.R u)+(∫ u in Ioi t,A.R u):=by
    rw [←hset,setIntegral_union hd measurableSet_Ioi hI hI']
  rw [intervalIntegral.integral_of_le ht,he]
  abel
#print axioms XuGap.actualWilsonCorrected_expansion
#print axioms XuGap.actualWilsonCorrected_tail
end XuGap
