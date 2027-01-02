import ActualFirstNativePhysicalSharpShapeComp432
import ActualFirstNativeXiLiteralW1BankRead432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{Z:Type}
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (wave:ℂ)
local notation "Read" => ActualOldCorrectedPhysicalRead432 n m
local notation "rX" => fun e:Link n=>[(Sum.inl (ActualOldPhysicalRead432.column e):Read)]
local notation "rF" => fun e:Link n=>[(Sum.inr e:Read)]
local notation "rVs" => fun e:Link n=>[(Sum.inl (ActualOldPhysicalRead432.incoming e):Read)]
local notation "rC" => fun e:Link m=>[(Sum.inl (ActualOldPhysicalRead432.coarse e):Read)]
local notation "Bank" => fun t=>actualOldNativeXiLiteralW1Bank432 L hL hn t cutF cutC η K a wave
local notation "Shape" => fun r t=>actualOldNativeXiLiteralW1Shape432 L hL hn r t cutF cutC η K a wave
theorem actualFirstNativeXiLiteralW1ShapeComp432(q r t:ActualOldNativeHeldPair432 n m):
    ActualFirstNativePrimitiveShapeComp432 (Shape q r) (Shape r t) (Shape q t):=
  actualFirstNativePhysicalSharpShapeComp432 L hL hn cutF cutC η K a rX rF rVs rC
    q.Vcolumn q.Vf q.Vstar q.Ustar r.Vcolumn r.Vf r.Vstar r.Ustar
    t.Vcolumn t.Vf t.Vstar t.Ustar wave wave wave
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeXiLiteralW1ShapeComp432
