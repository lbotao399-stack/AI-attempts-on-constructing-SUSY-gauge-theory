import ActualFirstNativePhysicalSharpRead432
/-! Actual original first sharp primitive bank's full local equality:
flat correction uses the same canonical fixed shape as coefficient
observer and exact composed shape. No independently supplied hFlat. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualRepairCompatiblePair851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}{agree:Read→Prop}
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF readVs:Link n→List Read)(readC:Link m→List Read)
variable (U V X:Config n)(W:Config m)(U' V' X':Config n)(W':Config m)
variable (hX:∀e,(∀r∈readX e,agree r)→U e=U' e)
variable (hF:∀e,(∀r∈readF e,agree r)→V e=V' e)
variable (hVs:∀e,(∀r∈readVs e,agree r)→X e=X' e)
variable (hC:∀e,(∀r∈readC e,agree r)→W e=W' e)
local notation "Primitive" =>actualOldNativeFirstPhysicalPrimitive432 L hL hn cutF cutC η K a readX readF readVs readC
local notation "Sharp" =>actualOldNativeFirstPhysicalSharp432 L hL hn cutF cutC η K a readX readF readVs readC
local notation "Shape" =>actualOldNativeFirstPhysicalPrimitiveShape432 L hL hn cutF cutC η K a readX readF readVs readC

theorem actualFirstNativePhysicalSharpReadShape432(z:ℂ):
    (actualFirstNativePhysicalSharpRead432 L hL hn cutF cutC η K a readX readF readVs readC
      U V X W U' V' X' W' hX hF hVs hC z).fixedShape=
      actualOldNativeFirstPhysicalSharpShape432 L hL hn cutF cutC η K a readX readF readVs readC
        U V X W U' V' X' W' z z:=by
  let hp:=Shape U V X W (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) z 0
  let hq:=Shape U' V' X' W' (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) z 0
  have he:=actualFirstNativePhysicalPrimitiveReadShape432 L hL hn cutF cutC η K a readX readF readVs readC
    U V X W U' V' X' W' hX hF hVs hC z
  have hs:=congrArg (fun k=>actualOldNativeReplaceSharpEndShape432 L hL hn k hp hq U U' cutF readX a) he
  exact hs
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativePhysicalSharpReadShape432
