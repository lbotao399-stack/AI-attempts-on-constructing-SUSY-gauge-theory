import OriginalActualRepairPrioritySelection851
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Actual original repair tag draw. Uniform transform of the
minimum selects the prescribed finite record bins; at any chosen
priority site its INDEPENDENT uniform symmetry tag remains uniform.
No conditioning on the tag value or replacement physical law. -/
namespace XuGap.ActualRepairPriorityLaw851
open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

def transformedLow (m:ℕ)(y:ℝ):Set (Priorities m):=
  {σ | σ∈priorityCube m ∧ cdf m (minPriority m σ)≤y}

theorem transformedLowEq (m:ℕ)(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
    transformedLow m (cdf m t)=low m t:=by
  ext σ
  constructor
  · rintro ⟨hσ,hm⟩
    have hmI:=minPriorityInCube m σ hσ
    have hmt:minPriority m σ≤t:=by
      by_contra! h
      exact (not_lt_of_ge hm) (cdfStrict m ht.1 hmI.2 h)
    exact (actualLowEvent m t σ hσ).mpr ((minPriorityRead m σ t).mp hmt)
  · intro h
    have hσ:σ∈priorityCube m:=h.1
    have hm: minPriority m σ≤t:=(minPriorityRead m σ t).mpr ((actualLowEvent m t σ hσ).mp h)
    have hmI:=minPriorityInCube m σ hσ
    refine ⟨hσ,?_⟩
    rcases lt_or_eq_of_le hm with hlt|heq
    · exact le_of_lt (cdfStrict m hmI.1 ht.2 hlt)
    · rw [heq]

theorem actualRecordBin (m:ℕ)(a b:ℝ)(ha:0≤a)(hab:a≤b)(hb:b≤1):
    (volume {σ:Priorities m | σ∈priorityCube m ∧ a<cdf m (minPriority m σ) ∧
      cdf m (minPriority m σ)≤b}).toReal=b-a:=by
  obtain ⟨s,hs,hes⟩:=actualQuantile m a ha (hab.trans hb)
  obtain ⟨t,ht,het⟩:=actualQuantile m b (ha.trans hab) hb
  have hst:s≤t:=by
    by_contra! h
    have hgt:=cdfStrict m ht.1 hs.2 h
    rw [het,hes] at hgt
    exact (not_lt_of_ge hab) hgt
  have he:{σ:Priorities m | σ∈priorityCube m ∧ a<cdf m (minPriority m σ) ∧
      cdf m (minPriority m σ)≤b}=transformedLow m b\transformedLow m a:=by
    ext σ
    simp only [transformedLow,mem_setOf_eq,mem_sdiff]
    constructor
    · rintro ⟨hσ,hlo,hhi⟩
      refine ⟨⟨hσ,hhi⟩,?_⟩
      exact fun h=>not_le_of_gt hlo h.2
    · rintro ⟨⟨hσ,hhi⟩,hn⟩
      exact ⟨hσ,lt_of_not_ge (fun h=>hn ⟨hσ,h⟩),hhi⟩
  rw [he,←hes,←het,transformedLowEq m t ht,transformedLowEq m s hs,
    actualQuantileBin m s t hs.1 hst ht.2]

theorem independentChosenSymmetry {I G:Type}[Fintype I][DecidableEq I][Fintype G][Nonempty G]
    (i:I)(f:G→ℝ):
    (∑ tags:I→G,(∏ _j:I,(Fintype.card G:ℝ)⁻¹)*f (tags i))=
      (Fintype.card G:ℝ)⁻¹*∑ g:G,f g:=by
  let u:ℝ:=(Fintype.card G:ℝ)⁻¹
  have hu:(Fintype.card G:ℝ)*u=1:=by
    unfold u;apply mul_inv_cancel₀;exact_mod_cast Fintype.card_ne_zero
  change (∑ tags:I→G,(∏ _j:I,u)*f (tags i))=u*_
  calc
    _=∑ tags:I→G,∏ j:I,u*(if j=i then f (tags j) else 1):=by
      apply Finset.sum_congr rfl
      intro tags _
      rw [Finset.prod_mul_distrib]
      have he:(∏ j:I,if j=i then f (tags j) else 1)=f (tags i):=by simp
      rw [he]
    _=∏ j:I,∑ g:G,u*(if j=i then f g else 1):=(Fintype.prod_sum (fun j:I=>fun g:G=>u*(if j=i then f g else 1))).symm
    _=_:=by
      have he:∀j:I,(∑ g:G,u*(if j=i then f g else 1))=if j=i then u*∑ g:G,f g else 1:=by
        intro j
        by_cases hj:j=i
        · simp [hj,Finset.mul_sum]
        · simp [hj,nsmul_eq_mul,hu]
      simp_rw [he]
      simp

/-- With priorities held fixed, the selected site is the actual
Borel first minimum. The independent tag sum is exactly uniform. -/
theorem actualSelectedSymmetry (m:ℕ){G:Type}[Fintype G][Nonempty G]
    (σ:Priorities m)(f:G→ℝ):
    (∑ tags:Fin (m+1)→G,(∏ _j:Fin (m+1),(Fintype.card G:ℝ)⁻¹)*f (tags (chosenMin m σ)))=
      (Fintype.card G:ℝ)⁻¹*∑ g:G,f g:=
  independentChosenSymmetry (chosenMin m σ) f

end
end XuGap.ActualRepairPriorityLaw851
#print axioms XuGap.ActualRepairPriorityLaw851.actualRecordBin
#print axioms XuGap.ActualRepairPriorityLaw851.independentChosenSymmetry
#print axioms XuGap.ActualRepairPriorityLaw851.actualSelectedSymmetry
