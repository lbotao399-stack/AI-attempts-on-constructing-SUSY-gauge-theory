import ActualOldNativeFirstPathShapes432
import ActualOldNativeShapeChain432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}


private def shapeCastLR432 {X Y Read:Type}
    {A B A' B':ActualCountableColorPath X Y Read}
    (ea:A=A')(eb:B=B')(h:ActualOldNativeFixedCountableShape432 A' B'):
    ActualOldNativeFixedCountableShape432 A B:=
  Eq.mpr (congrArg (fun X=>ActualOldNativeFixedCountableShape432 X B) ea)
    (Eq.mpr (congrArg (fun X=>ActualOldNativeFixedCountableShape432 A' X) eb) h)
private theorem shapeChainCastLR432 {X Y Read:Type}
    {A B C A' B' C':ActualCountableColorPath X Y Read}
    (ea:A=A')(eb:B=B')(ec:C=C')
    {hAB:ActualOldNativeFixedCountableShape432 A' B'}
    {hBC:ActualOldNativeFixedCountableShape432 B' C'}
    {hAC:ActualOldNativeFixedCountableShape432 A' C'}
    (h:ActualOldNativeShapeChain432 hAB hBC hAC):
    ActualOldNativeShapeChain432 (shapeCastLR432 ea eb hAB) (shapeCastLR432 eb ec hBC)
      (shapeCastLR432 ea ec hAC):=by
  cases ea;cases eb;cases ec
  exact h

theorem actualOldNativeBareProjectionShapeChain432(cut:NativeSite n)(U V W:Config n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeShapeChain432 (actualOldNativeBareProjectionShape432 cut U V rm stride a)
      (actualOldNativeBareProjectionShape432 cut V W rm stride a) (actualOldNativeBareProjectionShape432 cut U W rm stride a):=by
  let h:=fun A B=>actualOldNativeBareBlockShape432 (actualOldNativeBareCutH432 cut A) (actualOldNativeBareCutH432 cut B) 1 rm stride a
  let t:=fun A B=>actualOldNativeBareBlockShape432 (actualOldNativeBareCutSlack432 cut A) (actualOldNativeBareCutSlack432 cut B) 2 rm stride a
  let k:=actualOldNativeBareBlockLength432
  let d:=fun A B=>actualOldNativeBareBlockShape432 (actualOldNativeBareCutCappedPower432 cut A k) (actualOldNativeBareCutCappedPower432 cut B k) (2*k) rm stride a
  have hd:ActualOldNativeShapeChain432 (d U V) (d V W) (d U W):=by intro i j p;rfl
  have ht:ActualOldNativeShapeChain432 (t U V) (t V W) (t U W):=by intro i j p;rfl
  unfold actualOldNativeBareProjectionShape432
  dsimp only
  apply ActualOldNativeShapeChain432.scale
  apply ActualOldNativeShapeChain432.add (ActualOldNativeShapeChain432.refl _)
  apply ActualOldNativeShapeChain432.scale
  apply ActualOldNativeShapeChain432.mul (by intro i j p;rfl)
  apply ActualOldNativeShapeChain432.series
  intro j
  apply ActualOldNativeShapeChain432.series
  intro r
  split
  · rename_i hr
    exact shapeChainCastLR432 (if_pos hr) (if_pos hr) (if_pos hr) ((hd.pow j).mul (ht.pow r))
  · rename_i hr
    exact shapeChainCastLR432 (if_neg hr) (if_neg hr) (if_neg hr)
      (ActualOldNativeShapeChain432.refl (ActualCountableColorPath.zero : ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read))
theorem actualOldNativeBandProjectionShapeChain432(F:LiftVector→Fin 4→Fin 4→ℂ)(U V W:Config n)(cut:NativeSite n)
    (η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeShapeChain432 (actualOldNativeBandProjectionShape432 F F U V cut η K rm stride a)
      (actualOldNativeBandProjectionShape432 F F V W cut η K rm stride a)
      (actualOldNativeBandProjectionShape432 F F U W cut η K rm stride a):=by
  unfold actualOldNativeBandProjectionShape432
  apply ActualOldNativeShapeChain432.scale
  apply ActualOldNativeShapeChain432.add (ActualOldNativeShapeChain432.refl _)
  apply ActualOldNativeShapeChain432.mul (by intro i j p;rfl)
  apply ActualOldNativeShapeChain432.series
  intro k
  exact ActualOldNativeShapeChain432.pow (by intro i j p;rfl) k
theorem actualOldNativeAFShapeChain432
    {S₀ S₁ S₂:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {s01:ActualOldNativeFixedCountableShape432 S₀ S₁}{s12:ActualOldNativeFixedCountableShape432 S₁ S₂}{s02:ActualOldNativeFixedCountableShape432 S₀ S₂}
    (hs:ActualOldNativeShapeChain432 s01 s12 s02)(x y z:ℂ):
    ActualOldNativeShapeChain432 (actualOldNativeAFShape432 s01 x y)
      (actualOldNativeAFShape432 s12 y z) (actualOldNativeAFShape432 s02 x z):=by
  intro i j p
  cases i with
  | inl i=>rfl
  | inr i=>exact hs j i.val p
theorem actualOldNativeAGShapeChain432
    {S₀ S₁ S₂:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {s01:ActualOldNativeFixedCountableShape432 S₀ S₁}{s12:ActualOldNativeFixedCountableShape432 S₁ S₂}{s02:ActualOldNativeFixedCountableShape432 S₀ S₂}
    (hs:ActualOldNativeShapeChain432 s01 s12 s02)(x y z:ℂ):
    ActualOldNativeShapeChain432 (actualOldNativeAGShape432 s01 x y)
      (actualOldNativeAGShape432 s12 y z) (actualOldNativeAGShape432 s02 x z):=by
  intro i j p
  cases i with
  | inl i=>exact hs i.val j p
  | inr i=>rfl
theorem actualOldNativeGramShapeChain432
    {S₀ S₁ S₂:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P₀ P₁ P₂ B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
    {H₀ H₁ H₂:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {s01:ActualOldNativeFixedCountableShape432 S₀ S₁}{s12:ActualOldNativeFixedCountableShape432 S₁ S₂}{s02:ActualOldNativeFixedCountableShape432 S₀ S₂}
    {p01:ActualOldNativeFixedCountableShape432 P₀ P₁}{p12:ActualOldNativeFixedCountableShape432 P₁ P₂}{p02:ActualOldNativeFixedCountableShape432 P₀ P₂}
    {h01:ActualOldNativeFixedCountableShape432 H₀ H₁}{h12:ActualOldNativeFixedCountableShape432 H₁ H₂}{h02:ActualOldNativeFixedCountableShape432 H₀ H₂}
    (hs:ActualOldNativeShapeChain432 s01 s12 s02)(hp:ActualOldNativeShapeChain432 p01 p12 p02)(hh:ActualOldNativeShapeChain432 h01 h12 h02)(x y z:ℂ):
    ActualOldNativeShapeChain432
      (actualOldNativeGramShape432 s01 p01 (ActualOldNativeFixedCountableShape432.refl B) h01 x y)
      (actualOldNativeGramShape432 s12 p12 (ActualOldNativeFixedCountableShape432.refl B) h12 y z)
      (actualOldNativeGramShape432 s02 p02 (ActualOldNativeFixedCountableShape432.refl B) h02 x z):=by
  let hb:=ActualOldNativeShapeChain432.refl B
  exact ((((actualOldNativeAFShapeChain432 hs x y z).mul hb).mul hp).mul
    ((actualOldNativeAFShapeChain432 hs (star x) (star y) (star z)).mul hb).adj).add
      (((actualOldNativeAGShapeChain432 hs x y z).mul
        ((ActualOldNativeShapeChain432.refl _).add (hh.scale (-1) (-1) (-1)))).mul
            (actualOldNativeAGShapeChain432 hs (star x) (star y) (star z)).adj)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGramShapeChain432
