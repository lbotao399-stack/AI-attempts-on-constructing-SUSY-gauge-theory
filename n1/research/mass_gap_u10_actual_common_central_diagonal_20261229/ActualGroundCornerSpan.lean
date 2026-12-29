import XuGap.ActualCommonGraphWeakLimit
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

def actualGroundCornerSpan (F:ContinuumFields S.resolution ι):Submodule ℂ (H→L[ℂ]H):=
  Submodule.span ℂ (range (fun l:List (ActualGroundAtom F)=>actualGroundAtomCorner l))

theorem actualGroundCornerSpan_comm (X:H→L[ℂ]H)
    (hX:∀ l:List (ActualGroundAtom F),Commute X (actualGroundAtomCorner l))
    (Y:H→L[ℂ]H) (hY:Y∈actualGroundCornerSpan F):Commute X Y:=by
  induction hY using Submodule.span_induction with
  | mem y hy=>obtain ⟨l,rfl⟩:=hy; exact hX l
  | zero=>exact Commute.zero_right _
  | add a b _ _ ha hb=>exact ha.add_right hb
  | smul c a _ ha=>
    exact ha.smul_right c

theorem actualGroundCornerSpan_pairwise
    (hPair:∀ l q:List (ActualGroundAtom F),Commute (actualGroundAtomCorner l) (actualGroundAtomCorner q))
    (X Y:H→L[ℂ]H) (hX:X∈actualGroundCornerSpan F) (hY:Y∈actualGroundCornerSpan F):
    Commute X Y:=by
  apply actualGroundCornerSpan_comm X _ Y hY
  intro l
  exact (actualGroundCornerSpan_comm (actualGroundAtomCorner l) (hPair l) X hX).symm

theorem actualGroundCornerSpan_adjoint (X:H→L[ℂ]H) (hX:X∈actualGroundCornerSpan F):
    ContinuousLinearMap.adjoint X ∈ actualGroundCornerSpan F:=by
  induction hX using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨l,rfl⟩:=hx
    rw [actualGroundAtomCorner_adjoint]
    exact Submodule.subset_span ⟨_,rfl⟩
  | zero=>simp
  | add a b _ _ ha hb=>
    rw [←ContinuousLinearMap.star_eq_adjoint,star_add,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha=>
    rw [←ContinuousLinearMap.star_eq_adjoint,star_smul,ContinuousLinearMap.star_eq_adjoint]
    exact Submodule.smul_mem _ _ ha

theorem actualGroundCornerSpan_normal
    (hPair:∀ l q:List (ActualGroundAtom F),Commute (actualGroundAtomCorner l) (actualGroundAtomCorner q))
    (X:H→L[ℂ]H) (hX:X∈actualGroundCornerSpan F):
    Commute X (ContinuousLinearMap.adjoint X):=
  actualGroundCornerSpan_pairwise hPair X _ hX (actualGroundCornerSpan_adjoint X hX)

#print axioms XuGap.actualGroundCornerSpan_comm
#print axioms XuGap.actualGroundCornerSpan_pairwise
#print axioms XuGap.actualGroundCornerSpan_adjoint
#print axioms XuGap.actualGroundCornerSpan_normal
end XuGap
