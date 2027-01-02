import ActualOldOrdinaryAliasAdjointReads432
import ActualOldOrdinaryAliasGraphDecompose432
import ActualOldOrdinaryProjectedGraphPrincipal432
/-! Original Eq5 dual particle graph exact coordinate read.
For actual compression y, fine P AFᵀ y=0 and coarse
(1−H) AGᵀ y=z, actual graph ker and Yc=Σ t²Y_l force
AFᵀ y at l =(-Y_l(t_l zminus),t_l zminus).
No independent inverse or complex conjugation on strip. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryAliasParticleAdjointSolve432(L m:ℕ)(p:HistMomentum)
    (P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ)(H:Matrix (Fin 4) (Fin 4) ℂ)
    (Y:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)(Yc:Matrix (Fin 2) (Fin 2) ℂ)
    (hKl:∀l v,P l*ᵥv=0↔actualOldOrdinarySpinPlusRead432 v=-(Y l*ᵥactualOldOrdinarySpinMinusRead432 v))
    (hK:∀v,H*ᵥv=0↔actualOldOrdinarySpinPlusRead432 v=-(Yc*ᵥactualOldOrdinarySpinMinusRead432 v))
    (hGraph:Yc=∑l,(actualOldOrdinaryVariableAliasT432 L m p l)^2 • Y l)
    (y:ActualOldOrdinaryCompression432 L→ℂ)(z:Fin 4→ℂ)
    (h1:actualOldOrdinaryCellAliasBandDiagonal432 L P*ᵥ((actualOldOrdinaryVariableAFAlias432 L m p)ᵀ*ᵥy)=0)
    (h2:(1-H)*ᵥ((actualOldOrdinaryVariableAGAlias432 L m p)ᵀ*ᵥy)=z)
    (l:HistAlias L):
    (fun i=>((actualOldOrdinaryVariableAFAlias432 L m p)ᵀ*ᵥ y) (l,i))=
      actualOldOrdinaryCoarseEmptyJoin432 (Y l)
        (fun i=>actualOldOrdinaryVariableAliasT432 L m p l*actualOldOrdinarySpinMinusRead432 z i):=by
  let t:=actualOldOrdinaryVariableAliasT432 L m p
  let u:=(actualOldOrdinaryVariableAFAlias432 L m p)ᵀ*ᵥy
  let v:=(actualOldOrdinaryVariableAGAlias432 L m p)ᵀ*ᵥy
  let g:=fun i:Fin 2=>y (.inr (actualOldOrdinaryActualCoarseMinusIndex432 i))
  let f:=fun (l:HistAlias L) i=>y (.inl (actualOldOrdinaryActualFinePlusIndex432 L l i))
  have hfine(l:HistAlias L):P l*ᵥ(fun j=>u (l,j))=0:=by
    funext i
    rw [←actualOldOrdinaryAliasBandMulVec432 L P u l i,h1]
    rfl
  have hf(l:HistAlias L):actualOldOrdinarySpinPlusRead432 (fun j=>u (l,j))=f l:=by
    funext i
    exact actualOldOrdinaryAliasAFTransposePlus432 L m p y l i
  have hg(l:HistAlias L):actualOldOrdinarySpinMinusRead432 (fun j=>u (l,j))=t l • g:=by
    funext i
    exact actualOldOrdinaryAliasAFTransposeMinus432 L m p y l i
  have hfg(l:HistAlias L):f l=-(t l • (Y l*ᵥg)):=by
    have h:=(hKl l (fun j=>u (l,j))).mp (hfine l)
    rw [hf l,hg l,Matrix.mulVec_smul] at h
    exact h
  have hgv:actualOldOrdinarySpinMinusRead432 v=g:=by
    funext i
    exact actualOldOrdinaryAliasAGTransposeMinus432 L m p y i
  have hfv:actualOldOrdinarySpinPlusRead432 v=-(Yc*ᵥg):=by
    funext i
    have h:=actualOldOrdinaryAliasAGTransposePlus432 L m p y i
    change actualOldOrdinarySpinPlusRead432 v i=∑l,t l*f l i at h
    change actualOldOrdinarySpinPlusRead432 v i=-(Yc*ᵥg) i
    rw [h]
    have hh:=actualOldOrdinaryProjectedGraphSum432 t Y Yc hGraph g i
    calc
      _=-(∑l,t l^2*(Y l*ᵥg) i):=by
        rw [←Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro l _
        rw [hfg l]
        simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
        ring
      _=_:=by rw [hh]
  have hv0:H*ᵥv=0:=(hK v).mpr (by rw [hfv,hgv])
  have hv:v=z:=by
    change (1-H)*ᵥv=z at h2
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,hv0,sub_zero] at h2
    exact h2
  have hgz:g=actualOldOrdinarySpinMinusRead432 z:=by rw [←hgv,hv]
  have hu:=actualOldOrdinarySpinJoinRead432 (fun i=>u (l,i))
  rw [hf l,hg l,hfg l] at hu
  change (fun i=>u (l,i))=actualOldOrdinarySpinJoin432
    (-(Y l*ᵥ(t l•actualOldOrdinarySpinMinusRead432 z))) (t l•actualOldOrdinarySpinMinusRead432 z)
  rw [←hgz,Matrix.mulVec_smul]
  exact hu.symm
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasParticleAdjointSolve432
