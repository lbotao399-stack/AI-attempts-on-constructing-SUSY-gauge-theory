import ActualFirstNativeResolvedHeldBankReadOfShapeForAllKeep432
import ActualFirstNativeXiLiteralW1ShapeComp432
import ActualFirstNativeXiLiteralW1BankRead432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{Z:Type}
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (wave:ℂ)(raw:Z→Config n)(p0:ActualOldNativeHeldPair432 n m)(p:Z→ActualOldNativeHeldPair432 n m)
local notation "Read" => ActualOldCorrectedPhysicalRead432 n m
local notation "rX" => fun e:Link n=>[(Sum.inl (ActualOldPhysicalRead432.column e):Read)]
local notation "rF" => fun e:Link n=>[(Sum.inr e:Read)]
local notation "rVs" => fun e:Link n=>[(Sum.inl (ActualOldPhysicalRead432.incoming e):Read)]
local notation "rC" => fun e:Link m=>[(Sum.inl (ActualOldPhysicalRead432.coarse e):Read)]
local notation "Bank" => fun t=>actualOldNativeXiLiteralW1Bank432 L hL hn t cutF cutC η K a wave
local notation "Shape" => fun r t=>actualOldNativeXiLiteralW1Shape432 L hL hn r t cutF cutC η K a wave
variable (x y:Z)
local notation "AgreeT" => fun t:Read=>actualFirstNativeCorrectedTokenValue432 (raw x) (p x) t=actualFirstNativeCorrectedTokenValue432 (raw y) (p y) t
def actualFirstNativeXiLiteralW1ResolvedReadEq432 :=
  let Wt:Z→ActualOldNativePhysicalWickPrimitiveBank432 n m Read:=fun z=>Bank (p z)
  let sh:∀z,ActualOldNativePrimitiveShape432 (Bank p0) (Wt z):=fun z=>Shape p0 (p z)
  let hxy:ActualOldNativePrimitiveShape432 (Wt x) (Wt y):=Shape (p x) (p y)
  let e:ActualFirstNativePrimitiveReadAgreement432 (Wt x) (Wt y) AgreeT:=
    actualFirstNativeXiLiteralW1BankRead432 L hL hn cutF cutC η K a wave (raw x) (raw y) (p x) (p y)
  let he:e.fixedShape=hxy:=
    actualFirstNativeXiLiteralW1BankReadShape432 L hL hn cutF cutC η K a wave (raw x) (raw y) (p x) (p y)
  let hc:ActualFirstNativePrimitiveShapeComp432 (sh x) hxy (sh y):=
    actualFirstNativeXiLiteralW1ShapeComp432 L hL hn cutF cutC η K a wave p0 (p x) (p y)
  actualFirstNativeResolvedHeldBankReadOfShapeForAllKeep432 (Bank p0) Wt sh x y AgreeT e hxy he hc
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeXiLiteralW1ResolvedReadEq432
