import ActualHistoryCurvatureRankOne432
import ActualOrdinaryA0RegularMeromorphic432

/-! Actual finite one-form curvature Hessian identities on the
same actual meromorphic pole domain. These are the three exact
physical components used in the stationary alias equation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualHistRankOneKQ432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hr:actualHistoryMerRho432 S p≠0)(i:Fin 4):
    (∑j:Fin 4,actualHistRankOneK432 S p i j*histQ p j)=0:=by
  classical
  unfold actualHistRankOneK432
  simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  have hterm (j:Fin 4):
    ((histQ p i/S.Gmer p i)*(histQstar p j/S.Gmer p j)/
      actualHistoryMerRho432 S p)*histQ p j=
      (histQ p i/S.Gmer p i/actualHistoryMerRho432 S p)*
        (histQ p j*histQstar p j/S.Gmer p j):=by ring
  simp_rw [hterm,←Finset.mul_sum]
  have hd : (∑ x : Fin 4, if i=x then (S.Gmer p i)⁻¹*histQ p x else 0)=(S.Gmer p i)⁻¹*histQ p i:=by
    fin_cases i <;> simp [Fin.sum_univ_succ]
  rw [hd]
  change (S.Gmer p i)⁻¹*histQ p i-
    (histQ p i/S.Gmer p i/actualHistoryMerRho432 S p)*
      actualHistoryMerRho432 S p=0
  rw [div_mul_cancel₀ _ hr]
  ring

theorem actualHistQstarRankOneK432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hr:actualHistoryMerRho432 S p≠0)(j:Fin 4):
    (∑i:Fin 4,histQstar p i*actualHistRankOneK432 S p i j)=0:=by
  classical
  unfold actualHistRankOneK432
  simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  have hterm (i:Fin 4):
    histQstar p i*((histQ p i/S.Gmer p i)*(histQstar p j/S.Gmer p j)/
      actualHistoryMerRho432 S p)=
      (histQ p i*histQstar p i/S.Gmer p i)*
        (histQstar p j/S.Gmer p j/actualHistoryMerRho432 S p):=by ring
  simp_rw [hterm,←Finset.sum_mul]
  have hd : (∑ x : Fin 4, if x=j then histQstar p x*(S.Gmer p x)⁻¹ else 0)=histQstar p j*(S.Gmer p j)⁻¹:=by
    fin_cases j <;> simp [Fin.sum_univ_succ]
  rw [hd]
  change histQstar p j*(S.Gmer p j)⁻¹-
    actualHistoryMerRho432 S p*
      (histQstar p j/S.Gmer p j/actualHistoryMerRho432 S p)=0
  rw [mul_comm (actualHistoryMerRho432 S p),div_mul_cancel₀ _ hr]
  ring

theorem actualHistRankOneKG432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hG:∀i,S.Gmer p i≠0)(i j:Fin 4):
    actualHistRankOneK432 S p i j*S.Gmer p j=
      (if i=j then 1 else 0)-
        (histQ p i/S.Gmer p i)*histQstar p j/actualHistoryMerRho432 S p:=by
  unfold actualHistRankOneK432
  by_cases hij:i=j
  · subst j
    simp only [if_true]
    field_simp [hG i] <;> ring
  · simp only [hij,if_false]
    field_simp [hG i,hG j] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistRankOneKQ432
#print axioms Step17Source.Occupied.HardTwo.actualHistQstarRankOneK432
#print axioms Step17Source.Occupied.HardTwo.actualHistRankOneKG432
