import ActualOldOrdinaryAliasGraphActualAugmented432
import ActualOldOrdinaryCellFineBandAlias432
/-! Actual occupied alias-diagonal action is literal per-alias
spin action. Fixed occupied vectors and actual empty projection
vectors admit exact original graph coordinates, no arbitrary choice
or independent fit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryAliasBandMulVec432(L:ℕ)(P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ)
    (u:ActualOldOrdinaryFineSpin432 L→ℂ)(l:HistAlias L)(i:Fin 4):
    (actualOldOrdinaryCellAliasBandDiagonal432 L P *ᵥ u) (l,i)=
      (P l *ᵥ (fun j=>u (l,j))) i:=by
  unfold Matrix.mulVec dotProduct actualOldOrdinaryCellAliasBandDiagonal432
  rw [Fintype.sum_prod_type,Finset.sum_eq_single l]
  · simp
  · intro k _ hk;simp [Ne.symm hk]
  · simp

theorem actualOldOrdinaryAliasOccupiedDecompose432(L:ℕ)
    (P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ)(X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)
    (hR:∀l z,actualOldOrdinarySpinMinusRead432 (P l*ᵥ z)=
      X l*ᵥactualOldOrdinarySpinPlusRead432 (P l*ᵥ z))
    (u:ActualOldOrdinaryFineSpin432 L→ℂ)
    (hu:actualOldOrdinaryCellAliasBandDiagonal432 L P*ᵥu=u):
    u=actualOldOrdinaryFineGraphJoin432 L X (fun r=>u (r.1,actualOldOrdinaryPlusSpin432 r.2)):=by
  have hp(l:HistAlias L):P l*ᵥ (fun j=>u (l,j))=(fun j=>u (l,j)):=by
    funext i
    rw [←actualOldOrdinaryAliasBandMulVec432 L P u l i,hu]
  funext r
  have h:=hR r.1 (fun j=>u (r.1,j))
  rw [hp] at h
  have hj:=actualOldOrdinarySpinJoinRead432 (fun j=>u (r.1,j))
  rw [h] at hj
  exact (congrFun hj r.2).symm

theorem actualOldOrdinaryAliasEmptyDecompose432(H:Matrix (Fin 4) (Fin 4) ℂ)
    (Y:Matrix (Fin 2) (Fin 2) ℂ)(hK:∀z,H*ᵥz=0↔actualOldOrdinarySpinPlusRead432 z=
      -(Y*ᵥactualOldOrdinarySpinMinusRead432 z))
    (v:Fin 4→ℂ)(hv:(1-H)*ᵥ v=v):
    v=actualOldOrdinaryCoarseEmptyJoin432 Y (actualOldOrdinarySpinMinusRead432 v):=by
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_self] at hv
  have h:=(hK v).mp hv
  have hj:=actualOldOrdinarySpinJoinRead432 v
  rw [h] at hj
  exact hj.symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasBandMulVec432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasOccupiedDecompose432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasEmptyDecompose432
