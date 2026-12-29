import XuGap.ActualOriginalWordRationalRoster
import XuGap.ActualCommonRNPrimitiveRosterVacuumZero
noncomputable section
open Set
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (Ω:H) (v odd:ℕ→H) (B:ℕ→H→L[ℂ]H)
/-- One actual original vector roster: exact vacuum, rational
expressions of actual compact words, and original bounded odd slab
vectors, then all finite primitive products on these exact vectors.
No independently chosen selected vector is inserted. -/
def actualCombinedSourceBase : ℕ→H
  | 0=>Ω
  | n+1=>match Encodable.decode (α:=ActualRNWordExpression⊕ℕ) n with
    | none=>Ω
    | some (.inl e)=>actualRNWordExprEval v e
    | some (.inr j)=>odd j
def actualCombinedSourceRoster:=actualRNPrimitiveRoster (actualCombinedSourceBase Ω v odd) B
def actualCombinedExprIndex (e:ActualRNWordExpression):ℕ:=
  Encodable.encode (([]:List ℕ),Encodable.encode (Sum.inl e:ActualRNWordExpression⊕ℕ)+1)
def actualCombinedOddIndex (j:ℕ):ℕ:=
  Encodable.encode (([]:List ℕ),Encodable.encode (Sum.inr j:ActualRNWordExpression⊕ℕ)+1)
theorem actualCombinedSourceRoster_zero:actualCombinedSourceRoster Ω v odd B 0=Ω:=by
  rw [actualCombinedSourceRoster,actualRNPrimitiveRoster_zero]
  rfl
theorem actualCombinedSourceRoster_expr (e:ActualRNWordExpression):
    actualCombinedSourceRoster Ω v odd B (actualCombinedExprIndex e)=actualRNWordExprEval v e:=by
  unfold actualCombinedSourceRoster actualCombinedExprIndex
  rw [actualRNPrimitiveRoster_code]
  change actualCombinedSourceBase Ω v odd (Encodable.encode (Sum.inl e:ActualRNWordExpression⊕ℕ)+1)=_
  rw [actualCombinedSourceBase,Encodable.encodek]
theorem actualCombinedSourceRoster_odd (j:ℕ):
    actualCombinedSourceRoster Ω v odd B (actualCombinedOddIndex j)=odd j:=by
  unfold actualCombinedSourceRoster actualCombinedOddIndex
  rw [actualRNPrimitiveRoster_code]
  change actualCombinedSourceBase Ω v odd (Encodable.encode (Sum.inr j:ActualRNWordExpression⊕ℕ)+1)=_
  rw [actualCombinedSourceBase,Encodable.encodek]
theorem actualCombinedSourceRoster_add (a b:ActualRNWordExpression):
    actualCombinedSourceRoster Ω v odd B (actualCombinedExprIndex (.add a b))=
      actualCombinedSourceRoster Ω v odd B (actualCombinedExprIndex a)+
      actualCombinedSourceRoster Ω v odd B (actualCombinedExprIndex b):=by
  simp [actualCombinedSourceRoster_expr,actualRNWordExprEval]
theorem actualCombinedSourceRoster_scale (c:ℚ×ℚ) (a:ActualRNWordExpression):
    actualCombinedSourceRoster Ω v odd B (actualCombinedExprIndex (.scale c a))=
      actualRatComplex c•actualCombinedSourceRoster Ω v odd B (actualCombinedExprIndex a):=by
  simp [actualCombinedSourceRoster_expr,actualRNWordExprEval]
theorem actualCombinedSourceRoster_step (b n:ℕ):
    actualCombinedSourceRoster Ω v odd B (actualRNPrimitiveRoster_step b n)=
      B b (actualCombinedSourceRoster Ω v odd B n):=
  actualRNPrimitiveRoster_step_read _ _ b n
theorem actualCombinedSourceRoster_exprDense
    (hV:Dense (↑(Submodule.span ℂ (range v)):Set H)):
    DenseRange (actualCombinedSourceRoster Ω v odd B∘actualCombinedExprIndex∘actualRNWordExprEnum):=by
  refine (show Dense (range (actualRNWordExprEval v)) from actualRNWordExprEval_dense v hV).mono ?_
  rintro x ⟨e,rfl⟩
  refine ⟨Encodable.encode e,?_⟩
  simp only [Function.comp_apply,actualRNWordExprEnum_encode,actualCombinedSourceRoster_expr]
theorem actualCombinedSourceRoster_dense
    (hV:Dense (↑(Submodule.span ℂ (range v)):Set H)):
    DenseRange (actualCombinedSourceRoster Ω v odd B):=by
  refine (show Dense (range (actualRNWordExprEval v)) from actualRNWordExprEval_dense v hV).mono ?_
  rintro x ⟨e,rfl⟩
  exact ⟨actualCombinedExprIndex e,actualCombinedSourceRoster_expr Ω v odd B e⟩
#print axioms XuGap.actualCombinedSourceRoster_zero
#print axioms XuGap.actualCombinedSourceRoster_expr
#print axioms XuGap.actualCombinedSourceRoster_odd
#print axioms XuGap.actualCombinedSourceRoster_add
#print axioms XuGap.actualCombinedSourceRoster_scale
#print axioms XuGap.actualCombinedSourceRoster_step
#print axioms XuGap.actualCombinedSourceRoster_exprDense
#print axioms XuGap.actualCombinedSourceRoster_dense
end XuGap
