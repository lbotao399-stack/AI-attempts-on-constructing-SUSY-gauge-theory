import ActualOldOrdinaryVariableAugmentedMaps432
/-! Same reconstructed original variable AF/AG physical matrices,
their actual transpose at −p under true physical alias transform.
Literal reflected column from p223, not Hermitian inside complex strip.
Absent historical SameXBank byte rebind remains explicit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryVariableAFReflectedDFT432(L m:ℕ)(hL:0<L)[NeZero L](p:HistMomentum):
    actualOldOrdinarySpinCellDFT432 L p*(actualOldOrdinaryVariableAFAlias432 L m p)ᵀ=
      (actualOldOrdinaryVariableAFLiteral432 L m (-p))ᵀ*actualOldOrdinaryCompressionDFT432 L p:=by
  classical
  ext a b
  cases b with
  | inl f=>
    simp only [Matrix.mul_apply,Matrix.transpose_apply,actualOldOrdinaryVariableAFAlias432,
      actualOldOrdinaryVariableAFLiteral432,actualOldOrdinaryCompressionDFT432,Fintype.sum_sum_type,
      mul_zero,Finset.sum_const_zero,add_zero]
    rw [Finset.sum_eq_single f.val]
    · simp only [if_pos rfl,mul_one]
      by_cases ha:a.2.val<2
      · let t:ActualOldOrdinaryFinePlus432 L:=⟨a,ha⟩
        rw [Finset.sum_eq_single t]
        · simp [t]
        · intro g _ hg
          have hh:g.val≠a:=by intro he;apply hg;exact Subtype.ext he
          simp [hh]
        · simp
      · have hfa:a.2≠f.val.2:=by intro he;apply ha;simpa [he] using f.property
        rw [show actualOldOrdinarySpinCellDFT432 L p a f.val=0 by simp [actualOldOrdinarySpinCellDFT432,hfa]]
        symm
        simp only [if_true,mul_zero,zero_mul]
        apply Finset.sum_eq_zero;intro g _
        have hh:g.val≠a:=by intro he;apply ha;simpa [←he] using g.property
        simp [hh]
    · intro z _ hz;simp [Ne.symm hz]
    · simp
  | inr g=>
    simp only [Matrix.mul_apply,Matrix.transpose_apply,actualOldOrdinaryVariableAFAlias432,
      actualOldOrdinaryVariableAFLiteral432,actualOldOrdinaryCompressionDFT432,Fintype.sum_sum_type,
      Fintype.sum_prod_type,mul_zero,Finset.sum_const_zero,zero_add,actualOldOrdinarySpinCellDFT432,neg_neg]
    rw [Finset.sum_eq_single g]
    · simp only [if_pos rfl,mul_one]
      by_cases ha:g.val=a.2
      · have he:∀l:HistAlias L,
          (∑j:Fin 4,(if a.2=j then actualOldOrdinaryCellDFT432 L p a.1 l else 0)*
            (if g.val=j then actualOldOrdinaryVariableAliasT432 L m p l else 0))=
          actualOldOrdinaryCellDFT432 L p a.1 l*actualOldOrdinaryVariableAliasT432 L m p l:=by
          intro l
          rw [Finset.sum_eq_single a.2]
          · simp [ha]
          · intro j _ hj;simp [Ne.symm hj]
          · simp
        simp_rw [he,if_pos ha]
        simpa only [if_true,one_mul,mul_one,Matrix.mulVec,dotProduct] using congrFun (actualOldOrdinaryVariableColumnDFT432 L m hL p) a.1
      · have he:∀l:HistAlias L,
          (∑j:Fin 4,(if a.2=j then actualOldOrdinaryCellDFT432 L p a.1 l else 0)*
            (if g.val=j then actualOldOrdinaryVariableAliasT432 L m p l else 0))=0:=by
          intro l;apply Finset.sum_eq_zero;intro j _
          by_cases hj:a.2=j
          · have hg:g.val≠j:=fun h=>ha (h.trans hj.symm)
            simp [hj,hg]
          · simp [hj]
        simp_rw [he]
        simp [ha]
    · intro g' _ hg;simp [hg]
    · simp

theorem actualOldOrdinaryVariableAGReflectedDFT432(L m:ℕ)(hL:0<L)(hodd:L%2=1)[NeZero L](p:HistMomentum):
    (actualOldOrdinaryVariableAGLiteral432 L m (-p))ᵀ*actualOldOrdinaryCompressionDFT432 L p=
      (actualOldOrdinaryVariableAGAlias432 L m p)ᵀ:=by
  classical
  ext a b
  cases b with
  | inr g=>
    simp only [Matrix.mul_apply,Matrix.transpose_apply,actualOldOrdinaryVariableAGLiteral432,
      actualOldOrdinaryCompressionDFT432,actualOldOrdinaryVariableAGAlias432,Fintype.sum_sum_type,
      mul_zero,Finset.sum_const_zero,zero_add]
    rw [Finset.sum_eq_single g]
    · simp
    · intro z _ h;simp [h]
    · simp
  | inl f=>
    simp only [Matrix.mul_apply,Matrix.transpose_apply,actualOldOrdinaryVariableAGLiteral432,
      actualOldOrdinaryCompressionDFT432,actualOldOrdinaryVariableAGAlias432,Fintype.sum_sum_type,
      mul_zero,Finset.sum_const_zero,add_zero,actualOldOrdinarySpinCellDFT432]
    rw [←Equiv.sum_comp (actualOldOrdinaryFinePlusEquiv432 L).symm,Fintype.sum_prod_type]
    change (∑r:HistAlias L,∑j:{a:Fin 4//a.val<2},
      (if j.val=a then actualOldOrdinaryVariableColumnLiteral432 L m (-p) r else 0)*
      (if j.val=f.val.2 then actualOldOrdinaryCellDFT432 L p r f.val.1 else 0))=
      (if f.val.2=a then actualOldOrdinaryVariableAliasT432 L m p f.val.1 else 0)
    by_cases ha:f.val.2=a
    · have he:∀r:HistAlias L,
          (∑j:{a:Fin 4//a.val<2},(if j.val=a then actualOldOrdinaryVariableColumnLiteral432 L m (-p) r else 0)*
            (if j.val=f.val.2 then actualOldOrdinaryCellDFT432 L p r f.val.1 else 0))=
          actualOldOrdinaryVariableColumnLiteral432 L m (-p) r*actualOldOrdinaryCellDFT432 L p r f.val.1:=by
        intro r
        let g:{a:Fin 4//a.val<2}:=⟨f.val.2,f.property⟩
        rw [Finset.sum_eq_single g]
        · simp [g,ha]
        · intro j _ h
          have hh:j.val≠f.val.2:=by intro he;apply h;exact Subtype.ext he
          simp [hh]
        · simp
      simp_rw [he,if_pos ha]
      simpa only [Matrix.vecMul,dotProduct] using congrFun (actualOldOrdinaryVariableColumnReflectedVec432 L m hL hodd p) f.val.1
    · have he:∀r:HistAlias L,
          (∑j:{a:Fin 4//a.val<2},(if j.val=a then actualOldOrdinaryVariableColumnLiteral432 L m (-p) r else 0)*
            (if j.val=f.val.2 then actualOldOrdinaryCellDFT432 L p r f.val.1 else 0))=0:=by
        intro r;apply Finset.sum_eq_zero;intro j _
        by_cases h:j.val=f.val.2 <;> simp [h,ha]
      rw [if_neg ha]
      exact Finset.sum_eq_zero (fun r _=>he r)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableAFReflectedDFT432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableAGReflectedDFT432
