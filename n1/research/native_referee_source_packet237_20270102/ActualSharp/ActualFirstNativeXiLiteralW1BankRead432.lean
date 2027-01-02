import ActualFirstNativePhysicalSharpReadShape432
import ActualOldNativeXiLiteralW1Shape432
/-! Exact literal W1 numerical bank uses the four original singleton
physical role maps, with raw MID and site tokens also retained. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]
def actualFirstNativeCorrectedTokenValue432 (raw:Config n)(p:ActualOldNativeHeldPair432 n m):
    ActualOldCorrectedPhysicalRead432 n m→SU2
  | .inl (.raw e)=>raw e
  | .inl (.column e)=>p.Vcolumn e
  | .inl (.incoming e)=>p.Vstar e
  | .inl (.coarse e)=>p.Ustar e
  | .inr e=>p.Vf e
  | _=>1
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (wave:ℂ)(raw raw':Config n)(p q:ActualOldNativeHeldPair432 n m)
local notation "Read" => ActualOldCorrectedPhysicalRead432 n m
local notation "AgreeT" => fun t:Read=>actualFirstNativeCorrectedTokenValue432 raw p t=actualFirstNativeCorrectedTokenValue432 raw' q t
local notation "rX" => fun e:Link n=>[(Sum.inl (ActualOldPhysicalRead432.column e):Read)]
local notation "rF" => fun e:Link n=>[(Sum.inr e:Read)]
local notation "rVs" => fun e:Link n=>[(Sum.inl (ActualOldPhysicalRead432.incoming e):Read)]
local notation "rC" => fun e:Link m=>[(Sum.inl (ActualOldPhysicalRead432.coarse e):Read)]
local notation "Bank" => fun t=>actualOldNativeXiLiteralW1Bank432 L hL hn t cutF cutC η K a wave
def actualFirstNativeXiLiteralW1BankRead432:
    ActualFirstNativePrimitiveReadAgreement432 (Bank p) (Bank q) AgreeT:=
  actualFirstNativePhysicalSharpRead432 (agree:=AgreeT) L hL hn cutF cutC η K a rX rF rVs rC
    p.Vcolumn p.Vf p.Vstar p.Ustar q.Vcolumn q.Vf q.Vstar q.Ustar
    (fun e h=>h (.inl (.column e)) (by simp)) (fun e h=>h (.inr e) (by simp))
    (fun e h=>h (.inl (.incoming e)) (by simp)) (fun e h=>h (.inl (.coarse e)) (by simp)) wave
theorem actualFirstNativeXiLiteralW1BankReadShape432:
    (actualFirstNativeXiLiteralW1BankRead432 L hL hn cutF cutC η K a wave raw raw' p q).fixedShape=
      actualOldNativeXiLiteralW1Shape432 L hL hn p q cutF cutC η K a wave:=
  actualFirstNativePhysicalSharpReadShape432 (agree:=AgreeT) L hL hn cutF cutC η K a rX rF rVs rC
    p.Vcolumn p.Vf p.Vstar p.Ustar q.Vcolumn q.Vf q.Vstar q.Ustar
    (fun e h=>h (.inl (.column e)) (by simp)) (fun e h=>h (.inr e) (by simp))
    (fun e h=>h (.inl (.incoming e)) (by simp)) (fun e h=>h (.inl (.coarse e)) (by simp)) wave
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeCorrectedTokenValue432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeXiLiteralW1BankRead432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeXiLiteralW1BankReadShape432
