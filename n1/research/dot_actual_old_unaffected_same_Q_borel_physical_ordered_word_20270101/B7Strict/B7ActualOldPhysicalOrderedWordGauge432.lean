import B7ActualOldOrderedWordFullGaugeCongruence432
import B7ActualOldPhysicalColorGaugeDet432

/-! Actual physical Slot→original slotOrder and full ordered gauge
congruence. No arbitrary reordering sign or source division. -/
noncomputable section
namespace B7ActualOldPhysicalColorGauge
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators

theorem actual_orderedGauge_det_one (n:ℕ)(g:Site n→SU2):
    (orderedMatrix (groupMatrix n 4 g)).det=1:=by
  change (Matrix.reindex (slotOrder n) (slotOrder n) (groupMatrix n 4 g)).det=1
  rw [Matrix.det_reindex_self,full_det_one]

theorem actual_ordered_mul (n:ℕ)(A B:Op n):
    orderedMatrix (A*B)=orderedMatrix A*orderedMatrix B:=by
  classical
  ext i j
  simp only [orderedMatrix,Matrix.mul_apply]
  exact (Equiv.sum_comp (slotOrder n).symm
    (fun l=>A ((slotOrder n).symm i) l*B l ((slotOrder n).symm j))).symm

theorem actual_ordered_transpose (n:ℕ)(A:Op n):
    orderedMatrix Aᵀ=(orderedMatrix A)ᵀ:=rfl

theorem actual_ordered_mulVec (n:ℕ)(A:Op n)(f:Slot n→ℂ):
    (fun i=>(A*ᵥ f) ((slotOrder n).symm i))=
      orderedMatrix A*ᵥ (fun i=>f ((slotOrder n).symm i)):=by
  classical
  funext i
  simp only [orderedMatrix,Matrix.mulVec,dotProduct]
  exact (Equiv.sum_comp (slotOrder n).symm
    (fun l=>A ((slotOrder n).symm i) l*f l)).symm

theorem actualPhysicalWordGauge (n k:ℕ)(g:Site n→SU2)(A:Op n)(f:Fin k→Slot n→ℂ):
    orderedWord (slotCount n) k
      (orderedMatrix (groupMatrix n 4 g*A*(groupMatrix n 4 g)ᵀ))
      (fun j i=>(groupMatrix n 4 g*ᵥ f j) ((slotOrder n).symm i))=
    orderedWord (slotCount n) k (orderedMatrix A) (fun j i=>f j ((slotOrder n).symm i)):=by
  simp only [actual_ordered_mul,actual_ordered_transpose]
  have hs:(fun (j:Fin k) i=>(groupMatrix n 4 g*ᵥ f j) ((slotOrder n).symm i))=
      fun j=>orderedMatrix (groupMatrix n 4 g)*ᵥ (fun i=>f j ((slotOrder n).symm i)):=by
    funext j
    exact actual_ordered_mulVec n _ _
  rw [hs,B7ActualOldOrderedWordGauge.actual_orderedWord_congr,actual_orderedGauge_det_one,one_mul]

end B7ActualOldPhysicalColorGauge
#print axioms B7ActualOldPhysicalColorGauge.actualPhysicalWordGauge
