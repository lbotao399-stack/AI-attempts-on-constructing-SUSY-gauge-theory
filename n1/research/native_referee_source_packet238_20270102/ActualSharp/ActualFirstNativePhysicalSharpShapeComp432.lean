import ActualFirstNativeReplaceSharpShapeComp432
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
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (rX rF rVs:Link n→List Read)(rC:Link m→List Read)
variable (U0 V0 X0:Config n)(W0:Config m)(U1 V1 X1:Config n)(W1:Config m)
variable (U2 V2 X2:Config n)(W2:Config m)(v w z:ℂ)
local notation "Shape" =>actualOldNativeFirstPhysicalPrimitiveShape432 L hL hn cutF cutC η K a rX rF rVs rC
theorem actualFirstNativePhysicalPrimitiveShapeComp432:
    ActualFirstNativePrimitiveShapeComp432
      (Shape U0 V0 X0 W0 U1 V1 X1 W1 v w)
      (Shape U1 V1 X1 W1 U2 V2 X2 W2 w z)
      (Shape U0 V0 X0 W0 U2 V2 X2 W2 v z):=
  actualFirstNativeDistinctP1ShapeComp432 v w z
    (actualOldNativeSmoothColumnShapeComp432 L hL hn U0 U1 U2 cutF rX a)
    (actualOldNativeBareProjectionShapeComp432 cutF X0 X1 X2 rVs 1 a)
    (actualOldNativeBandProjectionShapeComp432
      (actualOldNativeOccupiedSpinFourier432 L hL .smooth)
      (actualOldNativeOccupiedSpinFourier432 L hL .smooth)
      (actualOldNativeOccupiedSpinFourier432 L hL .smooth) W0 W1 W2 cutC η K rC L a)
    (actualOldNativeFirstPhysicalKTShapeComp432 L hL hn cutF cutC η K a rX rF rC
      U0 V0 W0 U1 V1 W1 U2 V2 W2 v w z)
local notation "SharpShape" =>actualOldNativeFirstPhysicalSharpShape432 L hL hn cutF cutC η K a rX rF rVs rC
theorem actualFirstNativePhysicalSharpShapeComp432:
    ActualFirstNativePrimitiveShapeComp432
      (SharpShape U0 V0 X0 W0 U1 V1 X1 W1 v w)
      (SharpShape U1 V1 X1 W1 U2 V2 X2 W2 w z)
      (SharpShape U0 V0 X0 W0 U2 V2 X2 W2 v z):=
  actualFirstNativeReplaceSharpShapeComp432 L hL hn
    (Shape U0 V0 X0 W0 U1 V1 X1 W1 v w)
    (Shape U1 V1 X1 W1 U2 V2 X2 W2 w z)
    (Shape U0 V0 X0 W0 U2 V2 X2 W2 v z)
    (Shape U0 V0 X0 W0 (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) v 0)
    (Shape U1 V1 X1 W1 (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) w 0)
    (Shape U2 V2 X2 W2 (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) z 0)
    (actualFirstNativePhysicalPrimitiveShapeComp432 L hL hn cutF cutC η K a rX rF rVs rC
      U0 V0 X0 W0 U1 V1 X1 W1 U2 V2 X2 W2 v w z) U0 U1 U2 cutF rX a
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativePhysicalPrimitiveShapeComp432
#print axioms Step17Source.Occupied.Marked.actualFirstNativePhysicalSharpShapeComp432
