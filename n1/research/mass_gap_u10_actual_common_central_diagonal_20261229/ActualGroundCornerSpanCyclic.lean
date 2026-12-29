import XuGap.ActualGroundCornerSpan
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

def actualGroundCornerEval (v:H):(H→L[ℂ]H)→ₗ[ℂ]H where
  toFun X:=X v
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem actualGroundCornerSpan_eval (v:H):
    (actualGroundCornerSpan F).map (actualGroundCornerEval v)=
      Submodule.span ℂ (range (fun l:List (ActualGroundAtom F)=>actualGroundAtomCorner l v)):=by
  rw [actualGroundCornerSpan,Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨l,rfl⟩,rfl⟩
    exact ⟨l,rfl⟩
  · rintro ⟨l,rfl⟩
    exact ⟨actualGroundAtomCorner l,⟨l,rfl⟩,rfl⟩

theorem actualGroundCornerSpan_cyclic
    (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
    (hGround:S.cut 0 F.vacuum=F.vacuum):
    closure (↑((actualGroundCornerSpan F).map (actualGroundCornerEval (F.vacuum:H))):Set H)=
      (↑(LinearMap.range (S.cut 0).toLinearMap):Set H):=by
  rw [actualGroundCornerSpan_eval]
  exact actualGroundCorner_cyclic F hDense hGround

#print axioms XuGap.actualGroundCornerSpan_eval
#print axioms XuGap.actualGroundCornerSpan_cyclic
end XuGap
