import ActualFirstNativeDistinctP1ShapeComp432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 ActualOldNativeFixedCountableShape432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualFirstNativeReplaceSharpShapeComp432
    (L:ℕ)(hL:0<L)(hn:n=L*m)
    {A B C Flat:ActualOldNativePhysicalWickPrimitiveBank432 n m Read}
    (hAB:ActualOldNativePrimitiveShape432 A B)
    (hBC:ActualOldNativePrimitiveShape432 B C)
    (hAC:ActualOldNativePrimitiveShape432 A C)
    (hAF:ActualOldNativePrimitiveShape432 A Flat)
    (hBF:ActualOldNativePrimitiveShape432 B Flat)
    (hCF:ActualOldNativePrimitiveShape432 C Flat)
    (hComp:ActualFirstNativePrimitiveShapeComp432 hAB hBC hAC)
    (U V W:Config n)(cut:NativeSite n)(r:Link n→List Read)(a:ℝ):
    ActualFirstNativePrimitiveShapeComp432
      (actualOldNativeReplaceSharpEndShape432 L hL hn hAB hAF hBF U V cut r a)
      (actualOldNativeReplaceSharpEndShape432 L hL hn hBC hBF hCF V W cut r a)
      (actualOldNativeReplaceSharpEndShape432 L hL hn hAC hAF hCF U W cut r a):=by
  refine ⟨hComp.plus,hComp.J,hComp.minus,hComp.P,hComp.Pc,hComp.M0,hComp.Mc,?_,?_⟩
  · intro i j p
    cases p with
    | inl p=>rfl
    | inr p=>exact congrArg Sum.inr (hComp.Ep i j p)
  · intro i j p
    cases p with
    | inl p=>rfl
    | inr p=>exact congrArg Sum.inr (hComp.Eh i j p)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeReplaceSharpShapeComp432
