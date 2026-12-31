import OriginalActualOmittedSecondaryTransportPrice851

/-! Localized transported secondary loss with true owner support on
large inputs. Weak inputs outside A are not deleted; they still cost
the full bounded row norm. This is the original H2 owner charge, not
the global strong sum repeated once per component. -/
namespace XuGap.ActualOwnerOmittedSecondary851
open ActualOmittedSecondaryTransportPrice851 ActualNativeCurvatureChord851
open scoped Matrix BigOperators
noncomputable section
variable {F:Type} [Fintype F] [DecidableEq F]
variable (D:Finset F) (U:F→ActualFiniteSU2OverlapU01.SU2)
variable (ell:Matrix (F×Fin 3) (F×Fin 3) ℝ)

def ownerExcess (A:Finset F)(t:ℝ)(q:F):ℝ:=
  if q∈A then excess U t q else 0

omit [Fintype F] in
theorem ownerExcessNonneg (A:Finset F)(t:ℝ)(q:F):0≤ownerExcess U A t q:=by
  classical
  unfold ownerExcess
  split
  · exact excessNonneg U t q
  · exact le_rfl

theorem ownerTransportAbsTotal (A:Finset F) (t C:ℝ)(ht:0≤t)
    (hrow:∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|ell (p,a) q|≤C)
    (hcol:∀ q:F×Fin 3,∑ p:F×Fin 3,|ell p q|≤C)
    (hOwner:∀ p∈D,∀ a:Fin 3,∀ q:F×Fin 3,q.1∉A→t<chord (U q.1)→ell (p,a) q=0):
    (∑ p∈D,∑ a:Fin 3,|e U ell p a|)≤3*t*C*D.card+
      3*C*(∑ q∈ActualFailedSelectorWitnessPrice851.strong t (fun q=>chord (U q))∩A,chord (U q)):=by
  have hA:(∑ p∈D,∑ a:Fin 3,|e U ell p a|)≤
      ∑ p∈D,∑ a:Fin 3,(t*C+∑ q:F×Fin 3,|ell (p,a) q| *ownerExcess U A t q.1):=
    by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro a _
      refine (splitAbs U ell t C ht p a (hrow p a)).trans ?_
      refine add_le_add le_rfl ?_
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq:q.1∈A
      · simp [ownerExcess,hq]
      · by_cases hs:t<chord (U q.1)
        · simp [ownerExcess,hq,hOwner p hp a q hq hs]
        · simp [ownerExcess,hq,excess,hs]
  have hp(q:F×Fin 3):
      (∑ p∈D,∑ a:Fin 3,|ell (p,a) q|)≤C:=by
    calc
      _ ≤ ∑ p:F,∑ a:Fin 3,|ell (p,a) q|:=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _=>Finset.sum_nonneg (fun a _=>abs_nonneg _))
      _ = ∑ p:F×Fin 3,|ell p q|:=by rw [Fintype.sum_prod_type]
      _ ≤ C:=hcol q
  have hB:(∑ p∈D,∑ a:Fin 3,∑ q:F×Fin 3,|ell (p,a) q| *ownerExcess U A t q.1)≤
      C*(∑ q:F×Fin 3,ownerExcess U A t q.1):=by
    calc
      _ = ∑ p∈D,∑ q:F×Fin 3,∑ a:Fin 3,|ell (p,a) q| *ownerExcess U A t q.1:=by
        apply Finset.sum_congr rfl
        intro p _
        exact Finset.sum_comm
      _ = ∑ q:F×Fin 3,∑ p∈D,∑ a:Fin 3,|ell (p,a) q| *ownerExcess U A t q.1:=Finset.sum_comm
      _ = ∑ q:F×Fin 3,(∑ p∈D,∑ a:Fin 3,|ell (p,a) q|)*ownerExcess U A t q.1:=by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun p _=>by rw [Finset.sum_mul])
      _ ≤ _:=by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun q _=>mul_le_mul_of_nonneg_right (hp q) (ownerExcessNonneg U A t q.1))
  have hE:(∑ q:F×Fin 3,ownerExcess U A t q.1)=
      3*(∑ q∈ActualFailedSelectorWitnessPrice851.strong t (fun q=>chord (U q))∩A,chord (U q)):=by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,nsmul_eq_mul]
    rw [←Finset.mul_sum]
    congr 1
    have hset:ActualFailedSelectorWitnessPrice851.strong t (fun q=>chord (U q))∩A=
        Finset.univ.filter (fun q:F=>q∈A ∧ t<chord (U q)):=by
      ext q
      simp [ActualFailedSelectorWitnessPrice851.strong,and_comm]
    rw [hset,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq:q∈A <;> by_cases hs:t<chord (U q) <;> simp [ownerExcess,excess,hq,hs]
  rw [hE] at hB
  have hConst:(∑ p∈D,∑ a:Fin 3,(t*C))=3*t*C*D.card:=by
    simp [Finset.sum_const,nsmul_eq_mul]
    ring
  have hsplit:(∑ p∈D,∑ a:Fin 3,(t*C+∑ q:F×Fin 3,|ell (p,a) q| *ownerExcess U A t q.1))=
      (∑ p∈D,∑ a:Fin 3,(t*C))+
      (∑ p∈D,∑ a:Fin 3,∑ q:F×Fin 3,|ell (p,a) q| *ownerExcess U A t q.1):=by
    simp only [Finset.sum_add_distrib]
  rw [hsplit,hConst] at hA
  nlinarith only [hA,hB]

end
end XuGap.ActualOwnerOmittedSecondary851
#print axioms XuGap.ActualOwnerOmittedSecondary851.ownerTransportAbsTotal
