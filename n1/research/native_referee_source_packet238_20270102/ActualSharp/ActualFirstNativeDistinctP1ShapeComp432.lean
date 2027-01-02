import ActualFirstNativePhysicalSharpReadShape432
/-! Exact actual physical first W1 primitive shape coherence across
three held draws, including the literal flat-corrected open ends. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 ActualOldNativeFixedCountableShape432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
structure ActualFirstNativePrimitiveShapeComp432
    {A B C:ActualOldNativePhysicalWickPrimitiveBank432 n m Read}
    (f:ActualOldNativePrimitiveShape432 A B)(g:ActualOldNativePrimitiveShape432 B C)
    (h:ActualOldNativePrimitiveShape432 A C):Prop where
  plus:ActualOldNativeShapeComp432 f.plus g.plus h.plus
  J:ActualOldNativeShapeComp432 f.J g.J h.J
  minus:ActualOldNativeShapeComp432 f.minus g.minus h.minus
  P:ActualOldNativeShapeComp432 f.P g.P h.P
  Pc:ActualOldNativeShapeComp432 f.Pc g.Pc h.Pc
  M0:ActualOldNativeShapeComp432 f.M0 g.M0 h.M0
  Mc:ActualOldNativeShapeComp432 f.Mc g.Mc h.Mc
  Ep:ActualOldNativeShapeComp432 f.Ep g.Ep h.Ep
  Eh:ActualOldNativeShapeComp432 f.Eh g.Eh h.Eh
variable {S0 S1 S2:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
variable {P0 P1 P2 Q0 Q1 Q2:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {H0 H1 H2:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {K0 K1 K2:ActualCountableColorPath (ActualOldNativeSpinSite432 n⊕ActualOldNativeSpinSite432 m) (ActualOldNativeSpinCompression432 n m) Read}
variable {s01:ActualOldNativeFixedCountableShape432 S0 S1}{s12:ActualOldNativeFixedCountableShape432 S1 S2}{s02:ActualOldNativeFixedCountableShape432 S0 S2}
variable {p01:ActualOldNativeFixedCountableShape432 Q0 Q1}{p12:ActualOldNativeFixedCountableShape432 Q1 Q2}{p02:ActualOldNativeFixedCountableShape432 Q0 Q2}
variable {h01:ActualOldNativeFixedCountableShape432 H0 H1}{h12:ActualOldNativeFixedCountableShape432 H1 H2}{h02:ActualOldNativeFixedCountableShape432 H0 H2}
variable {k01:ActualOldNativeFixedCountableShape432 K0 K1}{k12:ActualOldNativeFixedCountableShape432 K1 K2}{k02:ActualOldNativeFixedCountableShape432 K0 K2}
theorem actualFirstNativeDistinctP1ShapeComp432(v w z:ℂ)
    (hs:ActualOldNativeShapeComp432 s01 s12 s02)
    (hp:ActualOldNativeShapeComp432 p01 p12 p02)
    (hh:ActualOldNativeShapeComp432 h01 h12 h02)
    (hk:ActualOldNativeShapeComp432 k01 k12 k02):
    ActualFirstNativePrimitiveShapeComp432
      (actualOldNativeDistinctP1PrimitiveShape432 (P0:=P0) (P0':=P1) s01 p01 h01 k01 v w)
      (actualOldNativeDistinctP1PrimitiveShape432 (P0:=P1) (P0':=P2) s12 p12 h12 k12 w z)
      (actualOldNativeDistinctP1PrimitiveShape432 (P0:=P0) (P0':=P2) s02 p02 h02 k02 v z):=by
  let hM:=actualOldNativeShapeCompMul432
    (actualOldNativeShapeCompMul432 (actualOldNativeShapeCompRefl432
      (ActualCountableColorPath.one : ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read))
      (actualOldNativeLeftShapeComp432 hk)) (actualOldNativeAFShapeComp432 v w z hs)
  exact ⟨actualOldNativeShapeCompRefl432 _,actualOldNativeShapeCompRefl432 _,
    actualOldNativeShapeCompRefl432 _,hp,
    actualOldNativeShapeCompAdd432 (actualOldNativeShapeCompRefl432 _) (actualOldNativeShapeCompScale432 (-1) (-1) (-1) hp),
    hM,actualOldNativeShapeCompAdd432 (actualOldNativeShapeCompRefl432 _) (actualOldNativeShapeCompScale432 (-1) (-1) (-1) hM),
    actualOldNativeShapeCompMul432 (actualOldNativeRightShapeComp432 hk) (actualOldNativeAFShapeComp432 v w z hs),
    actualOldNativeShapeCompMul432 (actualOldNativeShapeCompMul432
      (actualOldNativeShapeCompMul432 (actualOldNativeShapeCompRefl432 _) (actualOldNativeLeftShapeComp432 hk))
      (actualOldNativeAGShapeComp432 v w z hs)) hh⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeDistinctP1ShapeComp432
