import ActualOldOrdinaryGramAliasL2Maps432
import ActualOldOrdinaryAliasGraphActualAugmented432
/-! Exact Euclidean norm decomposition of the actual fine occupied
graph and coarse empty graph, and actual compressed fine-plus/
coarse-minus target coordinates. No extra spin dimension factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

theorem actualOldOrdinaryGramSpinJoinSq432(a b:Fin 2→ℂ):
    actualOldOrdinaryGramL2Vec432 (actualOldOrdinarySpinJoin432 a b)^2=
      actualOldOrdinaryGramL2Vec432 a^2+actualOldOrdinaryGramL2Vec432 b^2:=by
  simp only [actualOldOrdinaryGramL2VecSq432,actualOldOrdinarySpinJoin432,
    Fin.sum_univ_four,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_succ]
  change ‖a 0‖^2+‖a 1‖^2+‖b 0‖^2+‖b 1‖^2=(‖a 0‖^2+‖a 1‖^2)+(‖b 0‖^2+‖b 1‖^2)
  ring

theorem actualOldOrdinaryGramSpinJoinL2432(a b:Fin 2→ℂ):
    actualOldOrdinaryGramL2Vec432 (actualOldOrdinarySpinJoin432 a b)≤
      actualOldOrdinaryGramL2Vec432 a+actualOldOrdinaryGramL2Vec432 b:=by
  nlinarith [actualOldOrdinaryGramSpinJoinSq432 a b,
    actualOldOrdinaryGramL2VecNonneg432 (actualOldOrdinarySpinJoin432 a b),
    actualOldOrdinaryGramL2VecNonneg432 a,actualOldOrdinaryGramL2VecNonneg432 b]

theorem actualOldOrdinaryGramFineGraphL2432(L:ℕ)(X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)
    (a:HistAlias L×Fin 2→ℂ):
    actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryFineGraphJoin432 L X a)≤
      actualOldOrdinaryGramL2Vec432 a+actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryAliasGraphDiag432 X*ᵥ a):=by
  let b:=actualOldOrdinaryAliasGraphDiag432 X*ᵥ a
  have he:actualOldOrdinaryFineGraphJoin432 L X a=
      (fun r=>actualOldOrdinarySpinJoin432 (fun i=>a (r.1,i)) (fun i=>b (r.1,i)) r.2):=by
    funext r
    unfold actualOldOrdinaryFineGraphJoin432 b
    simp_rw [actualOldOrdinaryAliasGraphDiagRead432]
  have h:actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryFineGraphJoin432 L X a)^2=
      actualOldOrdinaryGramL2Vec432 a^2+actualOldOrdinaryGramL2Vec432 b^2:=by
    rw [he,actualOldOrdinaryGramL2ProdSq432,actualOldOrdinaryGramL2ProdSq432,
      actualOldOrdinaryGramL2ProdSq432]
    simp_rw [actualOldOrdinaryGramSpinJoinSq432,Finset.sum_add_distrib]
  exact (by nlinarith [actualOldOrdinaryGramL2VecNonneg432 (actualOldOrdinaryFineGraphJoin432 L X a),
    actualOldOrdinaryGramL2VecNonneg432 a,actualOldOrdinaryGramL2VecNonneg432 b] :
      actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryFineGraphJoin432 L X a)≤
       actualOldOrdinaryGramL2Vec432 a+actualOldOrdinaryGramL2Vec432 b)

theorem actualOldOrdinaryGramCoarseEmptyL2432(Y:Matrix (Fin 2) (Fin 2) ℂ)(b:Fin 2→ℂ):
    actualOldOrdinaryGramL2Vec432 (actualOldOrdinaryCoarseEmptyJoin432 Y b)≤
      actualOldOrdinaryGramL2Vec432 b+actualOldOrdinaryGramL2Vec432 (Y*ᵥ b):=by
  unfold actualOldOrdinaryCoarseEmptyJoin432
  have h:=actualOldOrdinaryGramSpinJoinL2432 (-(Y*ᵥ b)) b
  have hn:actualOldOrdinaryGramL2Vec432 (-(Y*ᵥ b))=actualOldOrdinaryGramL2Vec432 (Y*ᵥ b):=norm_neg ((EuclideanSpace.equiv (Fin 2) ℂ).symm (Y*ᵥ b))
  rw [hn,add_comm] at h
  exact h

def actualOldOrdinaryGramCompressionCoordEquiv432(L:ℕ):
    ActualOldOrdinaryCompression432 L ≃ ((HistAlias L×Fin 2)⊕Fin 2) where
  toFun i:=match i with
    | .inl f=>.inl (f.val.1,⟨f.val.2.val,f.property⟩)
    | .inr g=>.inr ⟨g.val.val-2,by have h:=g.val.isLt;omega⟩
  invFun i:=match i with
    | .inl f=>.inl (actualOldOrdinaryActualFinePlusIndex432 L f.1 f.2)
    | .inr g=>.inr (actualOldOrdinaryActualCoarseMinusIndex432 g)
  left_inv i:=by
    cases i with
    | inl f=>congr 1
    | inr g=>
      change Sum.inr (actualOldOrdinaryActualCoarseMinusIndex432 ⟨g.val.val-2, _⟩)=Sum.inr g
      apply congrArg Sum.inr
      apply Subtype.ext;apply Fin.ext
      change g.val.val-2+2=g.val.val
      have h:=g.property
      omega
  right_inv i:=by
    cases i with
    | inl f=>rfl
    | inr g=>
      congr 1

theorem actualOldOrdinaryGramCompressionCoordPrice432(L:ℕ)(x:ActualOldOrdinaryCompression432 L→ℂ):
    let f:=fun r:HistAlias L×Fin 2=>x (.inl (actualOldOrdinaryActualFinePlusIndex432 L r.1 r.2))
    let g:=fun i:Fin 2=>x (.inr (actualOldOrdinaryActualCoarseMinusIndex432 i))
    actualOldOrdinaryGramL2Vec432 f≤actualOldOrdinaryGramL2Vec432 x ∧
      actualOldOrdinaryGramL2Vec432 g≤actualOldOrdinaryGramL2Vec432 x:=by
  let f:=fun r:HistAlias L×Fin 2=>x (.inl (actualOldOrdinaryActualFinePlusIndex432 L r.1 r.2))
  let g:=fun i:Fin 2=>x (.inr (actualOldOrdinaryActualCoarseMinusIndex432 i))
  have he:=actualOldOrdinaryGramL2VecCongr432 (actualOldOrdinaryGramCompressionCoordEquiv432 L).symm x
  have hh:actualOldOrdinaryGramL2Vec432 x^2=actualOldOrdinaryGramL2Vec432 f^2+actualOldOrdinaryGramL2Vec432 g^2:=by
    rw [←he,actualOldOrdinaryGramL2SumSq432];rfl
  change actualOldOrdinaryGramL2Vec432 f≤_ ∧ actualOldOrdinaryGramL2Vec432 g≤_
  constructor <;> nlinarith [actualOldOrdinaryGramL2VecNonneg432 x,actualOldOrdinaryGramL2VecNonneg432 f,actualOldOrdinaryGramL2VecNonneg432 g]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramSpinJoinSq432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramFineGraphL2432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramCoarseEmptyL2432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramCompressionCoordPrice432
