import B7ActualOldSymScalarSelectedNumericCompleteRead432
import B7ActualOldNativeCoarseSelectedPost432
import ActualOldStationaryScalarAveragedRJDirectCompleteRead432
import B7ActualOldSymScalarSelectedCompletePairReads432
import ActualOldHistorySymLiteralTrialFlatContourRead432

/-! Direct actual selected closed scalar finite held family
read using its true fixed anchor and explicit complete
R/J pair-loop registry. Both endpoints reindexed once to
native before selecting any old/current role. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{Read Chart:Type}
variable (B:Chart→ActualOrdinaryCumulativeHeldBundle N M Read)(z0:Chart)
variable (agree:Chart→Read→Prop)
variable (H:∀z,ActualRootContourReadAgreement432 (B z0).contour (B z).contour (agree z))
variable (keep0:Finset (ActualOrdinaryCompressionLogKey (B z0)))

variable (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (gaugeIn gaugeOut:List ActualOrdinaryHistoryStep)(σin σout:ℝ)
variable (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
variable (incOut:ActualStationaryAxisIncidence M)(Rout:ActualStationaryScalarTensor M)
variable (a lo hi:ℝ)
variable (keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
variable (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
variable (keepRo:Finset (ActualFirstStationaryScalarRootKey incOut))
variable (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
variable (Scl:Chart→PathMatrix (Slot M) (Slot M))
variable (rX:∀z,ActualStationaryLink N→List Read)
variable (rUs:∀z,ActualStationaryLink M→List Read)
variable (rCl:∀z i j,(Scl z).Path i j→List Read)
/-- Separate true raw Scl path source and actual complete fixed
physical read lists. This is not an independently chosen log. -/
variable (uCl:∀z i j,(Scl z0).Path i j≃(Scl z).Path i j)
variable (wCl:∀z i j p,(Scl z).weight i j (uCl z i j p)=(Scl z0).weight i j p)
variable (qCl:∀z i j p,rCl z i j (uCl z i j p)=rCl z0 i j p)
/-- Fixed source root reads must not move with sampled raw
completion. Original actual same-cut read maps satisfy this. -/
variable (hX:∀z e,rX z e=rX z0 e)(hUs:∀z e,rUs z e=rUs z0 e)
local notation "K"=>actualOldScalarFixedContourKeep432 B z0 agree H keep0
local notation "P" z=>actualOldCumulativeScalarSelectedBank432 B s cutF cutC gaugeIn gaugeOut
    σin σout incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo K Scl z

local notation "idS"=>actualOldScalarSelectedFixedLabelIdentity432 B z0 agree H keep0
  s cutF cutC gaugeIn gaugeOut σin σout incIn Rin incOut Rout a lo hi
  keepRi keepJi keepRo keepJo Scl rX rUs rCl uCl wCl qCl hX hUs
variable (hRawX:∀z e,(∀b∈rX z0 e,agree z b)→(B z0).located.X e=(B z).located.X e)
variable (hRawUs:∀z e,(∀b∈rUs z0 e,agree z b)→(B z0).located.Ustar e=(B z).located.Ustar e)
local notation "cshift" => (fun _=>(((s.L-1)/2:ℕ):ZMod N.val):Paper.Lattice N)
local notation "rOld"=>fun e:ActualStationaryLink N=>rX z0 (e.1+cshift,e.2)
local notation "oldX" z=>fun e:ActualStationaryLink N=>(B z).located.X (e.1+cshift,e.2)

/-- Actual paired trial-wave contour coefficient receipt.
The direct SymRootLogReadEq432 supplies it. -/
variable (hLog:∀z i p,(∀b∈((B z0).contour.bank 0).reads i i p,agree z b)→
  (B z0).rootLog lo hi i p=(B z).rootLog lo hi i ((H z).atZero.shape i i p))
variable (hBaseAgree:∀b:Read,agree z0 b)
variable (hCl:∀z i j p,(∀b∈rCl z0 i j p,agree z b)→
  (Scl z0).coef i j p=(Scl z).coef i j (uCl z i j p))
local notation "ReadS"=>actualOldScalarSelectedCompleteReads432 B s cutF cutC gaugeIn gaugeOut
  σin σout incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo K Scl rX rUs rCl
local notation "OldRead"=>actualOldCumulativeScalarSelectedReads432 B s cutF cutC gaugeIn gaugeOut
  σin σout incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo K Scl rX rUs rCl
local notation "ExtraRead"=>actualOldScalarSelectedPairExtraReads432 B s cutF cutC gaugeIn gaugeOut
  σin σout incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo K Scl rX rUs


local notation "SL"=>actualOldCumulativeScalarHeldFamily432 B z0 s cutF cutC gaugeIn gaugeOut σin σout
  incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo K Scl rX rUs rCl idS
local notation "ReadSL"=>ReadS z0

/-- Actual selected closed scalar family coefficient at each
completion uses the same anchor path. Compare both the
base-to-base image and target image to the true anchor,
with complete pair-loop reads. The original raw Scl source
remains separately proven by actual held coarse queries. -/
theorem actualOldScalarSelectedHeldNumericalCompleteRead432(z:Chart)(i j:Slot M)
    (p:SL.shape.Path i j)(hp:∀e∈ReadSL i j p,agree z e):
    SL.coeff z0 i j p=SL.coeff z i j p:=by
  have h0:=actualOldScalarSelectedNumericCompleteRead432 B z0 agree H keep0
    s cutF cutC gaugeIn gaugeOut σin σout incIn Rin incOut Rout a lo hi
    keepRi keepJi keepRo keepJo Scl rX rUs rCl uCl wCl qCl hX hUs
    hRawX hRawUs hLog hBaseAgree hCl z0 i j p (fun e _=>hBaseAgree e)
  have hz:=actualOldScalarSelectedNumericCompleteRead432 B z0 agree H keep0
    s cutF cutC gaugeIn gaugeOut σin σout incIn Rin incOut Rout a lo hi
    keepRi keepJi keepRo keepJo Scl rX rUs rCl uCl wCl qCl hX hUs
    hRawX hRawUs hLog hBaseAgree hCl z i j p hp
  exact h0.symm.trans hz

local notation "SLn"=>actualOldNativeCoarseHeldPath432 M cutC SL
local notation "ReadSLn"=>actualOldNativeCoarseHeldReads432 M cutC SL ReadSL

theorem actualOldNativeScalarSelectedHeldNumericalCompleteRead432(z:Chart)
    (i j:XuGap.ActualFiniteSU2OverlapU01.Slot M.val)(p:SLn.shape.Path i j)
    (hp:∀e∈ReadSLn i j p,agree z e):
    SLn.coeff z0 i j p=SLn.coeff z i j p:=
  actualOldScalarSelectedHeldNumericalCompleteRead432 B z0 agree H keep0
    s cutF cutC gaugeIn gaugeOut σin σout incIn Rin incOut Rout a lo hi
    keepRi keepJi keepRo keepJo Scl rX rUs rCl uCl wCl qCl hX hUs
    hRawX hRawUs hLog hBaseAgree hCl z
    (actualOldNativeAuthorCoarseSlot432 M cutC i)
    (actualOldNativeAuthorCoarseSlot432 M cutC j) p hp

end
end Step17Source.Occupied.Marked
