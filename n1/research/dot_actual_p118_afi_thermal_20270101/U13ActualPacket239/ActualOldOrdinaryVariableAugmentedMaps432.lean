import ActualOldOrdinaryVariableColumnInverseDFT432
/-! Literal variable-m generalization of original pinned
ActualOccupiedFreeCellCompressionSymbol432 actualCellAF/AG:
fine plus component and coarse minus component, same true
centered column and reflected transpose. Missing original old
ActualFirstVariableSameXBank432 byte rebind remains explicit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000

abbrev ActualOldOrdinaryFineSpin432(L:ℕ):=HistAlias L×Fin 4
abbrev ActualOldOrdinaryFinePlus432(L:ℕ):={a:ActualOldOrdinaryFineSpin432 L // a.2.val<2}
abbrev ActualOldOrdinaryCoarseMinus432:={a:Fin 4 // 2≤a.val}
abbrev ActualOldOrdinaryCompression432(L:ℕ):=
  ActualOldOrdinaryFinePlus432 L⊕ActualOldOrdinaryCoarseMinus432

def actualOldOrdinaryFinePlusEquiv432(L:ℕ):
    ActualOldOrdinaryFinePlus432 L≃HistAlias L×{a:Fin 4//a.val<2} where
  toFun a:=(a.val.1,⟨a.val.2,a.property⟩)
  invFun a:=⟨(a.1,a.2.val),a.2.property⟩
  left_inv a:=rfl
  right_inv a:=rfl

def actualOldOrdinaryVariableAFLiteral432(L m:ℕ)(p:HistMomentum):
    Matrix (ActualOldOrdinaryCompression432 L) (ActualOldOrdinaryFineSpin432 L) ℂ:=
  fun a b=>match a with
  | .inl f=>if f.val=b then 1 else 0
  | .inr g=>if g.val=b.2 then actualOldOrdinaryVariableColumnLiteral432 L m (-p) b.1 else 0

def actualOldOrdinaryVariableAGLiteral432(L m:ℕ)(p:HistMomentum):
    Matrix (ActualOldOrdinaryCompression432 L) (Fin 4) ℂ:=
  fun a b=>match a with
  | .inl f=>if f.val.2=b then actualOldOrdinaryVariableColumnLiteral432 L m p f.val.1 else 0
  | .inr g=>if g.val=b then 1 else 0

def actualOldOrdinaryVariableAFAlias432(L m:ℕ)(p:HistMomentum):
    Matrix (ActualOldOrdinaryCompression432 L) (ActualOldOrdinaryFineSpin432 L) ℂ:=
  fun a b=>match a with
  | .inl f=>if f.val=b then 1 else 0
  | .inr g=>if g.val=b.2 then actualOldOrdinaryVariableAliasT432 L m p b.1 else 0

def actualOldOrdinaryVariableAGAlias432(L m:ℕ)(p:HistMomentum):
    Matrix (ActualOldOrdinaryCompression432 L) (Fin 4) ℂ:=
  fun a b=>match a with
  | .inl f=>if f.val.2=b then actualOldOrdinaryVariableAliasT432 L m p f.val.1 else 0
  | .inr g=>if g.val=b then 1 else 0

def actualOldOrdinaryCompressionDFT432(L:ℕ)(p:HistMomentum):
    Matrix (ActualOldOrdinaryCompression432 L) (ActualOldOrdinaryCompression432 L) ℂ:=
  fun a b=>match a,b with
  | .inl f,.inl g=>actualOldOrdinarySpinCellDFT432 L p f.val g.val
  | .inr f,.inr g=>if f=g then 1 else 0
  | _,_=>0

theorem actualOldOrdinaryVariableAFAliasDFT432(L m:ℕ)(hL:0<L)(hodd:L%2=1)[NeZero L](p:HistMomentum):
    actualOldOrdinaryVariableAFLiteral432 L m p*actualOldOrdinarySpinCellDFT432 L p=
      actualOldOrdinaryCompressionDFT432 L p*actualOldOrdinaryVariableAFAlias432 L m p:=by
  classical
  ext a b
  cases a with
  | inl f=>
    simp only [Matrix.mul_apply,actualOldOrdinaryVariableAFLiteral432,actualOldOrdinaryCompressionDFT432,
      actualOldOrdinaryVariableAFAlias432,Fintype.sum_sum_type,zero_mul,Finset.sum_const_zero,add_zero]
    rw [Finset.sum_eq_single f.val]
    · simp only [if_pos rfl,one_mul]
      by_cases hb:b.2.val<2
      · let t:ActualOldOrdinaryFinePlus432 L:=⟨b,hb⟩
        rw [Finset.sum_eq_single t]
        · simp [t]
        · intro g _ hg
          have hh:g.val≠b:=by intro he;apply hg;exact Subtype.ext he
          simp [hh]
        · simp
      · have hfb:f.val.2≠b.2:=by intro he;apply hb;simpa [←he] using f.property
        rw [show actualOldOrdinarySpinCellDFT432 L p f.val b=0 by simp [actualOldOrdinarySpinCellDFT432,hfb]]
        symm
        simp only [if_true,mul_zero]
        apply Finset.sum_eq_zero;intro g _
        have hh:g.val≠b:=by intro he;apply hb;simpa [←he] using g.property
        simp [hh]
    · intro z _ h; simp [Ne.symm h]
    · simp
  | inr g=>
    simp only [Matrix.mul_apply,actualOldOrdinaryVariableAFLiteral432,actualOldOrdinaryCompressionDFT432,
      actualOldOrdinaryVariableAFAlias432,Fintype.sum_sum_type,Fintype.sum_prod_type,zero_mul,
      Finset.sum_const_zero,zero_add,actualOldOrdinarySpinCellDFT432]
    rw [Finset.sum_eq_single g]
    · simp only [if_pos rfl,one_mul]
      by_cases hb:g.val=b.2
      · have he:∀r:HistAlias L,
          (∑j:Fin 4,(if g.val=j then actualOldOrdinaryVariableColumnLiteral432 L m (-p) r else 0)*
            (if j=b.2 then actualOldOrdinaryCellDFT432 L p r b.1 else 0))=
            actualOldOrdinaryVariableColumnLiteral432 L m (-p) r*actualOldOrdinaryCellDFT432 L p r b.1:=by
          intro r
          rw [Finset.sum_eq_single b.2]
          · simp [hb]
          · intro j _ h;simp [h]
          · simp
        simp_rw [he,if_pos hb]
        simpa only [if_true,one_mul,Matrix.vecMul,dotProduct] using congrFun (actualOldOrdinaryVariableColumnReflectedVec432 L m hL hodd p) b.1
      · have he:∀r:HistAlias L,(∑j:Fin 4,(if g.val=j then actualOldOrdinaryVariableColumnLiteral432 L m (-p) r else 0)*
            (if j=b.2 then actualOldOrdinaryCellDFT432 L p r b.1 else 0))=0:=by
          intro r;apply Finset.sum_eq_zero;intro j _
          by_cases h:j=b.2 <;> simp [h,hb]
        simp [he,hb]
    · intro g' _ hg;simp [Ne.symm hg]
    · simp

theorem actualOldOrdinaryVariableAGAliasDFT432(L m:ℕ)(hL:0<L)[NeZero L](p:HistMomentum):
    actualOldOrdinaryVariableAGLiteral432 L m p=
      actualOldOrdinaryCompressionDFT432 L p*actualOldOrdinaryVariableAGAlias432 L m p:=by
  classical
  ext a b
  cases a with
  | inr g=>
    simp only [actualOldOrdinaryVariableAGLiteral432,Matrix.mul_apply,actualOldOrdinaryCompressionDFT432,
      actualOldOrdinaryVariableAGAlias432,Fintype.sum_sum_type,zero_mul,Finset.sum_const_zero,zero_add]
    rw [Finset.sum_eq_single g]
    · simp
    · intro z _ h;simp [Ne.symm h]
    · simp
  | inl f=>
    simp only [actualOldOrdinaryVariableAGLiteral432,Matrix.mul_apply,actualOldOrdinaryCompressionDFT432,
      actualOldOrdinaryVariableAGAlias432,Fintype.sum_sum_type,zero_mul,Finset.sum_const_zero,add_zero,
      actualOldOrdinarySpinCellDFT432]
    rw [←Equiv.sum_comp (actualOldOrdinaryFinePlusEquiv432 L).symm,Fintype.sum_prod_type]
    change (if f.val.2=b then actualOldOrdinaryVariableColumnLiteral432 L m p f.val.1 else 0)=
      ∑r:HistAlias L,∑j:{a:Fin 4//a.val<2},
        (if f.val.2=j.val then actualOldOrdinaryCellDFT432 L p f.val.1 r else 0)*
        (if j.val=b then actualOldOrdinaryVariableAliasT432 L m p r else 0)
    by_cases hb:f.val.2=b
    · have he:∀r:HistAlias L,
          (∑j:{a:Fin 4//a.val<2},(if f.val.2=j.val then actualOldOrdinaryCellDFT432 L p f.val.1 r else 0)*
            (if j.val=b then actualOldOrdinaryVariableAliasT432 L m p r else 0))=
            actualOldOrdinaryCellDFT432 L p f.val.1 r*actualOldOrdinaryVariableAliasT432 L m p r:=by
        intro r
        let g:{a:Fin 4//a.val<2}:=⟨f.val.2,f.property⟩
        rw [Finset.sum_eq_single g]
        · simp [g,hb]
        · intro j _ h
          have hh:f.val.2≠j.val:=by intro he;apply h;exact Subtype.ext he.symm
          simp [hh]
        · simp
      simp_rw [he,if_pos hb]
      simpa only [Matrix.mulVec,dotProduct] using (congrFun (actualOldOrdinaryVariableColumnDFT432 L m hL p) f.val.1).symm
    · have he:∀r:HistAlias L,
        (∑j:{a:Fin 4//a.val<2},(if f.val.2=j.val then actualOldOrdinaryCellDFT432 L p f.val.1 r else 0)*
          (if j.val=b then actualOldOrdinaryVariableAliasT432 L m p r else 0))=0:=by
        intro r;apply Finset.sum_eq_zero;intro j _
        by_cases h:j.val=b <;> simp [h,hb]
      rw [if_neg hb]
      symm
      exact Finset.sum_eq_zero (fun r _=>he r)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableAFAliasDFT432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableAGAliasDFT432
