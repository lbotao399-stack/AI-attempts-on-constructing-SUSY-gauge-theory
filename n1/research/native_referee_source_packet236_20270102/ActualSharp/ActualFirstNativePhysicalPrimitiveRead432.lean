import ActualFirstNativeDistinctP1PrimitiveRead432
import ActualFirstNativePhysicalResolventKTRead432
/-! Actual physical first primitive read, literal original distinct-P1
builder specialized to same exact physical S/P0/P1/H/KT. The nine
field constructor is checked in one algebraic module; here no refit. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 ActualOldNativeFixedCountableShape432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}{agree:Read→Prop}
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF readVs:Link n→List Read)(readC:Link m→List Read)
variable (U V X:Config n)(W:Config m)(U' V' X':Config n)(W':Config m)
variable (hX:∀e,(∀r∈readX e,agree r)→U e=U' e)
variable (hF:∀e,(∀r∈readF e,agree r)→V e=V' e)
variable (hVs:∀e,(∀r∈readVs e,agree r)→X e=X' e)
variable (hC:∀e,(∀r∈readC e,agree r)→W e=W' e)
local notation "Fou" => actualOldNativeOccupiedSpinFourier432 L hL .smooth
local notation "Primitive" => actualOldNativeFirstPhysicalPrimitive432 L hL hn cutF cutC η K a readX readF readVs readC


def actualFirstNativePhysicalPrimitiveRead432(z:ℂ):
    ActualFirstNativePrimitiveReadAgreement432 (Primitive U V X W z) (Primitive U' V' X' W' z) agree := by
  unfold actualOldNativeFirstPhysicalPrimitive432
  exact actualFirstNativeDistinctP1PrimitiveRead432
    (actualOldNativeBareInitialCutColorProjectionBank432 cutF V readF 1 a)
    (actualOldNativeBareInitialCutColorProjectionBank432 cutF V' readF 1 a)
    (actualOldNativeSmoothReadAgreement432 L hL hn U U' cutF readX a hX)
    (actualOldNativeBareInitialCutColorProjectionRead432 cutF X X' readVs 1 a hVs)
    (actualOldNativeBandProjectionRead432 Fou W W' cutC η K readC L a hC)
    (actualFirstNativePhysicalKTRead432 L hL hn cutF cutC η K a readX readF readC U V W U' V' W' hX hF hC z) z

theorem actualFirstNativePhysicalPrimitiveReadShape432(z:ℂ):
    (actualFirstNativePhysicalPrimitiveRead432 L hL hn cutF cutC η K a readX readF readVs readC
      U V X W U' V' X' W' hX hF hVs hC z).fixedShape=
      actualOldNativeFirstPhysicalPrimitiveShape432 L hL hn cutF cutC η K a readX readF readVs readC
        U V X W U' V' X' W' z z:=by
  have hh:=actualFirstNativeDistinctP1PrimitiveReadShape432
    (actualOldNativeBareInitialCutColorProjectionBank432 cutF V readF 1 a)
    (actualOldNativeBareInitialCutColorProjectionBank432 cutF V' readF 1 a)
    (actualOldNativeSmoothReadAgreement432 L hL hn U U' cutF readX a hX)
    (actualOldNativeBareInitialCutColorProjectionRead432 cutF X X' readVs 1 a hVs)
    (actualOldNativeBandProjectionRead432 Fou W W' cutC η K readC L a hC)
    (actualFirstNativePhysicalKTRead432 L hL hn cutF cutC η K a readX readF readC U V W U' V' W' hX hF hC z) z
  rw [actualFirstNativeSmoothReadFixedShape432,actualFirstNativeBareProjectionReadFixedShape432,
    actualFirstNativeBandReadFixedShape432,actualFirstNativePhysicalKTReadShape432] at hh
  exact hh
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativePhysicalPrimitiveRead432
#print axioms Step17Source.Occupied.Marked.actualFirstNativePhysicalPrimitiveReadShape432
