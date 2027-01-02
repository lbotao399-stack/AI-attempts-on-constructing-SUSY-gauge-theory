import ActualOldOrdinaryAliasGraphActualAugmented432
/-! Literal AF and AG transpose read of any compression vector
y=(f_l,g), original fine+/coarse− physical coordinates.
Fine AFᵀ reads (f_l,t_l g), coarse AGᵀ reads
(Σ_l t_l f_l,g). No arbitrary replacement by adjoint on complex
strip. On real slice actual p287 supplies precise equality. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryAliasAFTransposePlus432(L m:ℕ)(p:HistMomentum)
    (y:ActualOldOrdinaryCompression432 L→ℂ)(l:HistAlias L)(i:Fin 2):
    ((actualOldOrdinaryVariableAFAlias432 L m p)ᵀ*ᵥ y) (l,actualOldOrdinaryPlusSpin432 i)=
      y (.inl (actualOldOrdinaryActualFinePlusIndex432 L l i)):=by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sum_type]
  have h1:(∑a:ActualOldOrdinaryFinePlus432 L,
      (if a.val=(l,actualOldOrdinaryPlusSpin432 i) then (1:ℂ) else 0)*y (.inl a))=
      y (.inl (actualOldOrdinaryActualFinePlusIndex432 L l i)):=by
    let a0:=actualOldOrdinaryActualFinePlusIndex432 L l i
    rw [Finset.sum_eq_single a0]
    · simp [a0,actualOldOrdinaryActualFinePlusIndex432]
    · intro a _ ha
      have hn:a.val≠(l,actualOldOrdinaryPlusSpin432 i):=by
        intro he;apply ha;apply Subtype.ext;exact he
      simp [hn]
    · simp
  have h2:(∑g:ActualOldOrdinaryCoarseMinus432,
      (if g.val=actualOldOrdinaryPlusSpin432 i then actualOldOrdinaryVariableAliasT432 L m p l else 0)*y (.inr g))=0:=by
    apply Finset.sum_eq_zero;intro g _
    have hn:g.val≠actualOldOrdinaryPlusSpin432 i:=by
      intro he;have h:=g.property;rw [he] at h;change (2:ℕ) ≤ i.val at h;omega
    simp [hn]
  change (∑a:ActualOldOrdinaryFinePlus432 L,
      (if a.val=(l,actualOldOrdinaryPlusSpin432 i) then (1:ℂ) else 0)*y (.inl a))+
    (∑g:ActualOldOrdinaryCoarseMinus432,
      (if g.val=actualOldOrdinaryPlusSpin432 i then actualOldOrdinaryVariableAliasT432 L m p l else 0)*y (.inr g))=_
  rw [h1,h2,add_zero]

theorem actualOldOrdinaryAliasAFTransposeMinus432(L m:ℕ)(p:HistMomentum)
    (y:ActualOldOrdinaryCompression432 L→ℂ)(l:HistAlias L)(i:Fin 2):
    ((actualOldOrdinaryVariableAFAlias432 L m p)ᵀ*ᵥ y) (l,actualOldOrdinaryMinusSpin432 i)=
      actualOldOrdinaryVariableAliasT432 L m p l*y (.inr (actualOldOrdinaryActualCoarseMinusIndex432 i)):=by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sum_type]
  have h1:(∑a:ActualOldOrdinaryFinePlus432 L,
      (if a.val=(l,actualOldOrdinaryMinusSpin432 i) then (1:ℂ) else 0)*y (.inl a))=0:=by
    apply Finset.sum_eq_zero;intro a _
    have hn:a.val≠(l,actualOldOrdinaryMinusSpin432 i):=by
      intro he
      have h:=a.property
      rw [he] at h
      change i.val+2<2 at h
      omega
    simp [hn]
  have h2:(∑g:ActualOldOrdinaryCoarseMinus432,
      (if g.val=actualOldOrdinaryMinusSpin432 i then actualOldOrdinaryVariableAliasT432 L m p l else 0)*y (.inr g))=
      actualOldOrdinaryVariableAliasT432 L m p l*y (.inr (actualOldOrdinaryActualCoarseMinusIndex432 i)):=by
    let g0:=actualOldOrdinaryActualCoarseMinusIndex432 i
    rw [Finset.sum_eq_single g0]
    · simp [g0,actualOldOrdinaryActualCoarseMinusIndex432]
    · intro g _ hg
      have hn:g.val≠actualOldOrdinaryMinusSpin432 i:=by intro he;apply hg;apply Subtype.ext;exact he
      simp [hn]
    · simp
  change (∑a:ActualOldOrdinaryFinePlus432 L,
      (if a.val=(l,actualOldOrdinaryMinusSpin432 i) then (1:ℂ) else 0)*y (.inl a))+
    (∑g:ActualOldOrdinaryCoarseMinus432,
      (if g.val=actualOldOrdinaryMinusSpin432 i then actualOldOrdinaryVariableAliasT432 L m p l else 0)*y (.inr g))=_
  rw [h1,h2,zero_add]

theorem actualOldOrdinaryAliasAGTransposeMinus432(L m:ℕ)(p:HistMomentum)
    (y:ActualOldOrdinaryCompression432 L→ℂ)(i:Fin 2):
    ((actualOldOrdinaryVariableAGAlias432 L m p)ᵀ*ᵥ y) (actualOldOrdinaryMinusSpin432 i)=
      y (.inr (actualOldOrdinaryActualCoarseMinusIndex432 i)):=by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sum_type]
  have h1:(∑a:ActualOldOrdinaryFinePlus432 L,
      (if a.val.2=actualOldOrdinaryMinusSpin432 i then actualOldOrdinaryVariableAliasT432 L m p a.val.1 else 0)*y (.inl a))=0:=by
    apply Finset.sum_eq_zero;intro a _
    have hn:a.val.2≠actualOldOrdinaryMinusSpin432 i:=by
      intro he
      have h:=a.property
      rw [he] at h
      change i.val+2<2 at h
      omega
    simp [hn]
  have h2:(∑g:ActualOldOrdinaryCoarseMinus432,
      (if g.val=actualOldOrdinaryMinusSpin432 i then (1:ℂ) else 0)*y (.inr g))=
      y (.inr (actualOldOrdinaryActualCoarseMinusIndex432 i)):=by
    let g0:=actualOldOrdinaryActualCoarseMinusIndex432 i
    rw [Finset.sum_eq_single g0]
    · simp [g0,actualOldOrdinaryActualCoarseMinusIndex432]
    · intro g _ hg
      have hn:g.val≠actualOldOrdinaryMinusSpin432 i:=by intro he;apply hg;apply Subtype.ext;exact he
      simp [hn]
    · simp
  change (∑a:ActualOldOrdinaryFinePlus432 L,
      (if a.val.2=actualOldOrdinaryMinusSpin432 i then actualOldOrdinaryVariableAliasT432 L m p a.val.1 else 0)*y (.inl a))+
    (∑g:ActualOldOrdinaryCoarseMinus432,
      (if g.val=actualOldOrdinaryMinusSpin432 i then (1:ℂ) else 0)*y (.inr g))=_
  rw [h1,h2,zero_add]

def actualOldOrdinaryFinePlusFin2Equiv432(L:ℕ):HistAlias L×Fin 2≃ActualOldOrdinaryFinePlus432 L where
  toFun r:=actualOldOrdinaryActualFinePlusIndex432 L r.1 r.2
  invFun r:=(r.val.1,⟨r.val.2.val,r.property⟩)
  left_inv r:=by cases r;rfl
  right_inv r:=by apply Subtype.ext;apply Prod.ext <;> rfl

theorem actualOldOrdinaryAliasAGTransposePlus432(L m:ℕ)(p:HistMomentum)
    (y:ActualOldOrdinaryCompression432 L→ℂ)(i:Fin 2):
    ((actualOldOrdinaryVariableAGAlias432 L m p)ᵀ*ᵥ y) (actualOldOrdinaryPlusSpin432 i)=
      ∑l:HistAlias L,actualOldOrdinaryVariableAliasT432 L m p l*y (.inl (actualOldOrdinaryActualFinePlusIndex432 L l i)):=by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sum_type]
  have h1:(∑a:ActualOldOrdinaryFinePlus432 L,
      (if a.val.2=actualOldOrdinaryPlusSpin432 i then actualOldOrdinaryVariableAliasT432 L m p a.val.1 else 0)*y (.inl a))=
      ∑l:HistAlias L,actualOldOrdinaryVariableAliasT432 L m p l*y (.inl (actualOldOrdinaryActualFinePlusIndex432 L l i)):=by
    rw [←Equiv.sum_comp (actualOldOrdinaryFinePlusFin2Equiv432 L),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl;intro l _
    have he(j:Fin 2):actualOldOrdinaryPlusSpin432 j=actualOldOrdinaryPlusSpin432 i↔j=i:=by
      constructor
      · intro h;apply Fin.ext;exact congrArg (fun a:Fin 4=>a.val) h
      · intro h;rw [h]
    change (∑j:Fin 2,(if actualOldOrdinaryPlusSpin432 j=actualOldOrdinaryPlusSpin432 i
      then actualOldOrdinaryVariableAliasT432 L m p l else 0)*y (.inl (actualOldOrdinaryActualFinePlusIndex432 L l j)))=_
    simp_rw [he]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj;simp [hj]
    · simp
  have h2:(∑g:ActualOldOrdinaryCoarseMinus432,
      (if g.val=actualOldOrdinaryPlusSpin432 i then (1:ℂ) else 0)*y (.inr g))=0:=by
    apply Finset.sum_eq_zero;intro g _
    have hn:g.val≠actualOldOrdinaryPlusSpin432 i:=by
      intro he;have h:=g.property;rw [he] at h;change (2:ℕ) ≤ i.val at h;omega
    simp [hn]
  change (∑a:ActualOldOrdinaryFinePlus432 L,
      (if a.val.2=actualOldOrdinaryPlusSpin432 i then actualOldOrdinaryVariableAliasT432 L m p a.val.1 else 0)*y (.inl a))+
    (∑g:ActualOldOrdinaryCoarseMinus432,
      (if g.val=actualOldOrdinaryPlusSpin432 i then (1:ℂ) else 0)*y (.inr g))=_
  rw [h1,h2,add_zero]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasAFTransposePlus432

#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasAFTransposeMinus432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasAGTransposeMinus432

#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasAGTransposePlus432
