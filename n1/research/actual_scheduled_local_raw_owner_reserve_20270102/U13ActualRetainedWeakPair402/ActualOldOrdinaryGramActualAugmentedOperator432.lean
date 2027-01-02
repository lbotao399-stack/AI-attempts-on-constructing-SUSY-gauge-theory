import ActualOldOrdinaryGramSparseL2Operator432
import ActualOldOrdinaryVariableAugmentedMaps432
/-! Original alias augmented maps, exact sparse-support
representation. Their transposes use the same complex t, no
analytically invalid Hermitian replacement. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 2000000
def actualOldOrdinaryGramAFMap432(L:ℕ)(j:ActualOldOrdinaryFineSpin432 L):Option (ActualOldOrdinaryCompression432 L):=
  if h:j.2.val<2 then some (Sum.inl ⟨j,h⟩) else some (Sum.inr ⟨j.2,by omega⟩)
def actualOldOrdinaryGramAFWeight432(L m:ℕ)(p:HistMomentum)(j:ActualOldOrdinaryFineSpin432 L):ℂ:=
  if j.2.val<2 then 1 else actualOldOrdinaryVariableAliasT432 L m p j.1
def actualOldOrdinaryGramAGMap432(L:ℕ)(j:ActualOldOrdinaryCompression432 L):Option (Fin 4):=
  some (match j with | .inl f=>f.val.2 | .inr g=>g.val)
def actualOldOrdinaryGramAGWeight432(L m:ℕ)(p:HistMomentum)(j:ActualOldOrdinaryCompression432 L):ℂ:=
  match j with | .inl f=>actualOldOrdinaryVariableAliasT432 L m p f.val.1 | .inr _=>1

theorem actualOldOrdinaryGramActualAFSparse432(L m:ℕ)(p:HistMomentum):
    actualOldOrdinaryVariableAFAlias432 L m p=
      actualOldOrdinaryGramSparseMap432 (actualOldOrdinaryGramAFMap432 L) (actualOldOrdinaryGramAFWeight432 L m p):=by
  ext i j
  cases i with
  | inl a=>
    by_cases h:j.2.val<2
    · simp [actualOldOrdinaryVariableAFAlias432,actualOldOrdinaryGramSparseMap432,actualOldOrdinaryGramAFMap432,actualOldOrdinaryGramAFWeight432,h,Subtype.ext_iff,eq_comm]
    · have h':a.val≠j:=by intro e;apply h;rw [←e];exact a.property
      simp [actualOldOrdinaryVariableAFAlias432,actualOldOrdinaryGramSparseMap432,actualOldOrdinaryGramAFMap432,actualOldOrdinaryGramAFWeight432,h,h']
  | inr a=>
    by_cases h:j.2.val<2
    · have hn:a.val≠j.2:=by intro e;have ha:=a.property;rw [e] at ha;omega
      simp [actualOldOrdinaryVariableAFAlias432,actualOldOrdinaryGramSparseMap432,actualOldOrdinaryGramAFMap432,actualOldOrdinaryGramAFWeight432,h,hn]
    · simp [actualOldOrdinaryVariableAFAlias432,actualOldOrdinaryGramSparseMap432,actualOldOrdinaryGramAFMap432,actualOldOrdinaryGramAFWeight432,h,Subtype.ext_iff,eq_comm]

theorem actualOldOrdinaryGramActualAGSparse432(L m:ℕ)(p:HistMomentum):
    (actualOldOrdinaryVariableAGAlias432 L m p)ᵀ=
      actualOldOrdinaryGramSparseMap432 (actualOldOrdinaryGramAGMap432 L) (actualOldOrdinaryGramAGWeight432 L m p):=by
  ext i j
  cases j <;> simp [Matrix.transpose_apply,actualOldOrdinaryVariableAGAlias432,actualOldOrdinaryGramSparseMap432,actualOldOrdinaryGramAGMap432,actualOldOrdinaryGramAGWeight432]

theorem actualOldOrdinaryGramAFRowSquare432(L m:ℕ)(p:HistMomentum)(i:ActualOldOrdinaryCompression432 L):
    (∑j∈Finset.univ.filter (fun j=>actualOldOrdinaryGramAFMap432 L j=some i),‖actualOldOrdinaryGramAFWeight432 L m p j‖^2)≤
      1+(∑l:HistAlias L,‖actualOldOrdinaryVariableAliasT432 L m p l‖^2):=by
  rw [Finset.sum_filter]
  cases i with
  | inl i=>
    have h:∀j:ActualOldOrdinaryFineSpin432 L,
      (if actualOldOrdinaryGramAFMap432 L j=some (.inl i) then ‖actualOldOrdinaryGramAFWeight432 L m p j‖^2 else 0)=if j=i.val then (1:ℝ) else 0:=by
      intro j
      by_cases hj:j=i.val
      · subst j;simp [actualOldOrdinaryGramAFMap432,actualOldOrdinaryGramAFWeight432,i.property]
      · by_cases h:j.2.val<2 <;> simp [actualOldOrdinaryGramAFMap432,actualOldOrdinaryGramAFWeight432,h,hj,Subtype.ext_iff]
    simp_rw [h]
    simp
    positivity
  | inr i=>
    have h:∀j:ActualOldOrdinaryFineSpin432 L,
      (if actualOldOrdinaryGramAFMap432 L j=some (.inr i) then ‖actualOldOrdinaryGramAFWeight432 L m p j‖^2 else 0)=if j.2=i.val then ‖actualOldOrdinaryVariableAliasT432 L m p j.1‖^2 else 0:=by
      intro j
      by_cases hj:j.2=i.val
      · have hn:¬j.2.val<2:=by rw [hj];have hi:=i.property;omega
        have hi : 1 < i.val.val := by have h:=i.property;omega
        have hi' : ¬ i.val.val ≤ 1 := by omega
        simp [actualOldOrdinaryGramAFMap432,actualOldOrdinaryGramAFWeight432,hn,hj,Subtype.ext_iff,hi,hi']
      · by_cases h:j.2.val<2 <;> simp [actualOldOrdinaryGramAFMap432,actualOldOrdinaryGramAFWeight432,h,hj,Subtype.ext_iff]
    simp_rw [h]
    rw [Fintype.sum_prod_type]
    simp
theorem actualOldOrdinaryGramSubtypeSumLe432{A:Type*}[Fintype A](R:A→Prop)[DecidablePred R]
    (F:A→ℝ)(hF:∀a,0≤F a):(∑j:{a:A//R a},F j.val)≤∑a:A,F a:=by
  classical
  have h:(Finset.univ:Finset {a:A//R a})=(Finset.univ:Finset A).subtype R:=by
    ext j; simp
  rw [h,Finset.sum_subtype_eq_sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _=>hF a)

theorem actualOldOrdinaryGramAGRowSquare432(L m:ℕ)(p:HistMomentum)(i:Fin 4):
    (∑j∈Finset.univ.filter (fun j=>actualOldOrdinaryGramAGMap432 L j=some i),‖actualOldOrdinaryGramAGWeight432 L m p j‖^2)≤
      1+(∑l:HistAlias L,‖actualOldOrdinaryVariableAliasT432 L m p l‖^2):=by
  rw [Finset.sum_filter,Fintype.sum_sum_type]
  have hf:(∑j:ActualOldOrdinaryFinePlus432 L,if actualOldOrdinaryGramAGMap432 L (.inl j)=some i then ‖actualOldOrdinaryGramAGWeight432 L m p (.inl j)‖^2 else 0)≤
      ∑l:HistAlias L,‖actualOldOrdinaryVariableAliasT432 L m p l‖^2:=by
    classical
    let F:=fun j:ActualOldOrdinaryFineSpin432 L=>if j.2=i then ‖actualOldOrdinaryVariableAliasT432 L m p j.1‖^2 else 0
    have h:(∑j:ActualOldOrdinaryFinePlus432 L,if actualOldOrdinaryGramAGMap432 L (.inl j)=some i then ‖actualOldOrdinaryGramAGWeight432 L m p (.inl j)‖^2 else 0)=∑j:ActualOldOrdinaryFinePlus432 L,F j.val:=by simp [F,actualOldOrdinaryGramAGMap432,actualOldOrdinaryGramAGWeight432]
    rw [h]
    calc
      _≤∑j:ActualOldOrdinaryFineSpin432 L,F j:=actualOldOrdinaryGramSubtypeSumLe432 (fun j:ActualOldOrdinaryFineSpin432 L=>j.2.val<2) F (fun j=>by dsimp [F]; positivity)
      _=_:=by rw [Fintype.sum_prod_type];simp [F]
  have hr:(∑j:ActualOldOrdinaryCoarseMinus432,if actualOldOrdinaryGramAGMap432 L (.inr j)=some i then ‖actualOldOrdinaryGramAGWeight432 L m p (.inr j)‖^2 else 0)≤1:=by
    classical
    let F:=fun j:Fin 4=>if j=i then (1:ℝ) else 0
    have h:(∑j:ActualOldOrdinaryCoarseMinus432,if actualOldOrdinaryGramAGMap432 L (.inr j)=some i then ‖actualOldOrdinaryGramAGWeight432 L m p (.inr j)‖^2 else 0)=∑j:ActualOldOrdinaryCoarseMinus432,F j.val:=by simp [F,actualOldOrdinaryGramAGMap432,actualOldOrdinaryGramAGWeight432]
    rw [h]
    calc
      _≤∑j:Fin 4,F j:=actualOldOrdinaryGramSubtypeSumLe432 (fun j:Fin 4=>2≤j.val) F (fun j=>by dsimp [F];positivity)
      _=1:=by simp [F]
  linarith

theorem actualOldOrdinaryGramActualAugmentedOperator432(L m:ℕ)(p:HistMomentum)(C:ℝ)
    (hC:0≤C)(hT:1+(∑l:HistAlias L,‖actualOldOrdinaryVariableAliasT432 L m p l‖^2)≤C^2):
    ‖actualOldOrdinaryVariableAFAlias432 L m p‖≤C ∧
    ‖(actualOldOrdinaryVariableAFAlias432 L m p)ᵀ‖≤C ∧
    ‖actualOldOrdinaryVariableAGAlias432 L m p‖≤C ∧
    ‖(actualOldOrdinaryVariableAGAlias432 L m p)ᵀ‖≤C:=by
  rw [actualOldOrdinaryGramActualAFSparse432]
  nth_rw 1 [←Matrix.transpose_transpose (actualOldOrdinaryVariableAGAlias432 L m p)]
  rw [actualOldOrdinaryGramActualAGSparse432]
  exact ⟨actualOldOrdinaryGramSparseForward432 _ _ C hC (fun i=>(actualOldOrdinaryGramAFRowSquare432 L m p i).trans hT),
    actualOldOrdinaryGramSparseTranspose432 _ _ C hC (fun i=>(actualOldOrdinaryGramAFRowSquare432 L m p i).trans hT),
    actualOldOrdinaryGramSparseTranspose432 _ _ C hC (fun i=>(actualOldOrdinaryGramAGRowSquare432 L m p i).trans hT),
    actualOldOrdinaryGramSparseForward432 _ _ C hC (fun i=>(actualOldOrdinaryGramAGRowSquare432 L m p i).trans hT)⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramActualAFSparse432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramActualAGSparse432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramAFRowSquare432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramAGRowSquare432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramActualAugmentedOperator432
