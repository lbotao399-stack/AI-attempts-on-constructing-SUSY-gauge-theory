import B7ActualOldOrderedWordSourceBasis432
import LatticeDag.Exchange

/-! Original physical row is the actual FreeAlgebra row of LatticeGap.
The noncommutative ordered product expands into the original mon basis. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open LatticeGap LatticeDag.Exchange XuGap.ActualFiniteSU2OverlapU01
open B7ActualOldOrderedWordGauge
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def rows (k:ℕ)(f:Fin k→Slot n→ℂ):Obs n :=
  (List.ofFn (fun j=>LatticeGap.row (f j))).prod

theorem rows_expand (k:ℕ)(f:Fin k→Slot n→ℂ):
    rows k f=∑u:Fin k→Slot n,(∏j:Fin k,f j (u j)) • mon (List.ofFn u):=by
  classical
  induction k with
  | zero => simp [rows,mon]
  | succ k ih =>
    rw [rows,List.ofFn_succ,List.prod_cons]
    change LatticeGap.row (f 0)*rows k (fun j=>f j.succ)=_
    rw [ih]
    unfold LatticeGap.row
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
    simp_rw [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    rw [←Fintype.sum_prod_type (fun p:Slot n×(Fin k→Slot n)=>((∏j:Fin k,f j.succ (p.2 j))*f 0 p.1) • (FreeAlgebra.ι ℂ p.1 * mon (List.ofFn p.2)))]
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1)=>Slot n))
    intro u
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,Fin.prod_univ_succ,List.ofFn_succ,mon_cons]
    rw [mul_comm]
    
theorem berezinOf_rows (M:Op n)(k:ℕ)(f:Fin k→Slot n→ℂ):
    berezinOf M (rows k f)=orderedWord (slotCount n) k (orderedMatrix M)
      (fun j i=>f j ((slotOrder n).symm i)):=by
  classical
  rw [rows_expand,map_sum]
  simp_rw [map_smul]
  rw [actual_orderedWord_expand_source_basis]
  apply Fintype.sum_equiv (Equiv.piCongrRight (fun _=>slotOrder n))
  intro u
  have hm:berezinOf M (mon (List.ofFn u))=orderedWord (slotCount n) k (orderedMatrix M)
      (fun j i=>if (slotOrder n).symm i=u j then 1 else 0):=by
    rw [berezinOf_mon]
    simp only [List.get_ofFn]
    have hl (l:ℕ)(h:l=k):
        orderedWord (slotCount n) l (orderedMatrix M)
          (fun j i=>if (slotOrder n).symm i=u (Fin.cast h j) then 1 else 0)=
        orderedWord (slotCount n) k (orderedMatrix M)
          (fun j i=>if (slotOrder n).symm i=u j then 1 else 0):=by
      subst l
      rfl
    exact hl _ (List.length_ofFn)
  rw [hm]
  simp only [smul_eq_mul,Equiv.piCongrRight_apply,Pi.map_apply,Equiv.symm_apply_apply]
  congr 1
  unfold basisRows
  congr 1
  funext j i
  change (if (slotOrder n).symm i=u j then (1:ℂ) else 0) = (if i=(slotOrder n) (u j) then 1 else 0)
  simp [Equiv.symm_apply_eq]

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.berezinOf_rows
