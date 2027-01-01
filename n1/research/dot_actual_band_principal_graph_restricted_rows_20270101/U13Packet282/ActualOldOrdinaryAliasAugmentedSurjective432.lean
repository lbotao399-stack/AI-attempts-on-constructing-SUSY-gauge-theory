import ActualOldOrdinaryAliasGraphActualAugmented432
import ActualOldOrdinaryAliasGraphVectorReads432
import ActualOldOrdinaryAugmentedGraphVectorSolve432
import ActualOldOrdinaryCellFineBandAlias432
/-! Genuine actual reconstructed original variable augmented map
AF_alias on occupied fine graph and AG_alias on empty coarse graph.
Same true t_l and literal fine+ and coarse− rows. Exact real
graph data imply restricted sum surjective via original
coarse two-dimensional 1+XcYc inverse, no fitted inverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryAliasFineGraphFixed432(L:ℕ)
    (P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ)
    (X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)
    (hP:∀l a,P l *ᵥ actualOldOrdinarySpinJoin432 a (X l *ᵥ a)=actualOldOrdinarySpinJoin432 a (X l *ᵥ a))
    (a:HistAlias L×Fin 2→ℂ):
    actualOldOrdinaryCellAliasBandDiagonal432 L P *ᵥ actualOldOrdinaryFineGraphJoin432 L X a=
      actualOldOrdinaryFineGraphJoin432 L X a:=by
  funext r
  unfold Matrix.mulVec dotProduct actualOldOrdinaryCellAliasBandDiagonal432
  rw [Fintype.sum_prod_type,Finset.sum_eq_single r.1]
  · simp only [if_pos rfl]
    exact congrFun (hP r.1 (fun i=>a (r.1,i))) r.2
  · intro l _ hl;simp [Ne.symm hl]
  · simp

theorem actualOldOrdinaryAliasCoarseEmptyFixed432(H:Matrix (Fin 4) (Fin 4) ℂ)
    (Y:Matrix (Fin 2) (Fin 2) ℂ)(hH:∀b,H *ᵥ actualOldOrdinaryCoarseEmptyJoin432 Y b=0)(b:Fin 2→ℂ):
    (1-H)*ᵥ actualOldOrdinaryCoarseEmptyJoin432 Y b=actualOldOrdinaryCoarseEmptyJoin432 Y b:=by
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,hH,sub_zero]

theorem actualOldOrdinaryAliasAugmentedSurjective432(L m:ℕ)(p:HistMomentum)
    (P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ)(H:Matrix (Fin 4) (Fin 4) ℂ)
    (X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)(Xc Y:Matrix (Fin 2) (Fin 2) ℂ)
    (hP:∀l a,P l *ᵥ actualOldOrdinarySpinJoin432 a (X l *ᵥ a)=actualOldOrdinarySpinJoin432 a (X l *ᵥ a))
    (hH:∀b,H *ᵥ actualOldOrdinaryCoarseEmptyJoin432 Y b=0)
    (hGraph:Xc=∑l,(actualOldOrdinaryVariableAliasT432 L m p l)^2 • X l)
    (hUnit:IsUnit (1+Xc*Y).det)(x:ActualOldOrdinaryCompression432 L→ℂ):
    ∃(u:ActualOldOrdinaryFineSpin432 L→ℂ)(v:Fin 4→ℂ),
      actualOldOrdinaryCellAliasBandDiagonal432 L P *ᵥ u=u ∧ (1-H)*ᵥ v=v ∧
      actualOldOrdinaryVariableAFAlias432 L m p *ᵥ u+actualOldOrdinaryVariableAGAlias432 L m p *ᵥ v=x:=by
  let t:=actualOldOrdinaryVariableAliasT432 L m p
  let XX:=actualOldOrdinaryAliasGraphDiag432 X
  let U:=actualOldOrdinaryAliasGraphUp432 t
  let D:=actualOldOrdinaryAliasGraphDown432 t
  let f:=fun r:HistAlias L×Fin 2=>x (.inl (actualOldOrdinaryActualFinePlusIndex432 L r.1 r.2))
  let g:=fun i:Fin 2=>x (.inr (actualOldOrdinaryActualCoarseMinusIndex432 i))
  have hGc:Xc=D*XX*U:=hGraph.trans (actualOldOrdinaryAliasGraphCompression432 X t).symm
  let b:=(1+Xc*Y)⁻¹ *ᵥ (g-(D*XX)*ᵥ f)
  let a:=f+(U*Y)*ᵥ b
  have hs:=actualOldOrdinaryAugmentedGraphVectorSolve432 XX U D Xc Y hGc hUnit f g
  change a-(U*Y)*ᵥ b=f ∧ (D*XX)*ᵥ a+b=g at hs
  let u:=actualOldOrdinaryFineGraphJoin432 L X a
  let v:=actualOldOrdinaryCoarseEmptyJoin432 Y b
  refine ⟨u,v,actualOldOrdinaryAliasFineGraphFixed432 L P X hP a,
    actualOldOrdinaryAliasCoarseEmptyFixed432 H Y hH b,?_⟩
  funext k
  cases k with
  | inl k=>
    let i:Fin 2:=⟨k.val.2.val,k.property⟩
    let l:=k.val.1
    have hk:k=actualOldOrdinaryActualFinePlusIndex432 L l i:=by apply Subtype.ext;apply Prod.ext <;> rfl
    rw [hk]
    change _=f (l,i)
    rw [actualOldOrdinaryActualAugmentedFinePlus432 L m p X Y a b l i]
    have h:=congrFun hs.1 (l,i)
    change a (l,i)-((U*Y)*ᵥ b) (l,i)=f (l,i) at h
    rw [←Matrix.mulVec_mulVec] at h
    rw [actualOldOrdinaryAliasGraphUpRead432 t (Y*ᵥ b) l i] at h
    exact h
  | inr k=>
    let i:Fin 2:=⟨k.val.val-2,by have h:=k.val.isLt;omega⟩
    have hk:k=actualOldOrdinaryActualCoarseMinusIndex432 i:=by
      apply Subtype.ext;apply Fin.ext
      change k.val.val=i.val+2
      dsimp [i];have h:=k.property;omega
    rw [hk]
    change _=g i
    rw [actualOldOrdinaryActualAugmentedCoarseMinus432 L m p X Y a b i]
    have h:=congrFun hs.2 i
    change ((D*XX)*ᵥ a) i+b i=g i at h
    rw [←Matrix.mulVec_mulVec,actualOldOrdinaryAliasGraphDownRead432 t _ i] at h
    dsimp only [XX] at h
    simp_rw [actualOldOrdinaryAliasGraphDiagRead432 X a] at h
    exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasFineGraphFixed432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasAugmentedSurjective432
