import B7ActualOldSymScalarSelectedFixedLabelIdentity432
import ActualOldStationaryScalarAveragedRJDirectCompleteRead432
import B7ActualOldSymScalarSelectedCompletePairReads432
import ActualOldHistorySymLiteralTrialFlatContourRead432

/-! Exact numerical selected old scalar path after explicit
complete pair-loop read re-registration. The actual previously
unrecovered external R/J RootRead inclusion is no longer a
hypothesis: the physical graph uses old list PLUS literal
complete pair-loop reads. Same root, coefficient and label.
Source-only. -/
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

theorem actualOldScalarMappedContourNumericCompleteRead432(z:Chart)(p:K z0)
    (hr:∀b∈((B z0).contour.bank 0).reads p.val.1 p.val.1 p.val.2,agree z b):
    let q:=actualOldScalarContourKeepBetween432 B z0 agree H keep0 z p
    (B z0).rootLog lo hi p.val.1 p.val.2=(B z).rootLog lo hi q.val.1 q.val.2:=by
  let q0:keep0:=(actualOldScalarFixedContourKeepEquiv432 B z0 agree H keep0 z0).symm p
  have h0:actualOldScalarFixedContourKeepEquiv432 B z0 agree H keep0 z0 q0=p:=
    (actualOldScalarFixedContourKeepEquiv432 B z0 agree H keep0 z0).apply_symm_apply p
  have hread:= (H z0).atZero.sameReads q0.val.1 q0.val.1 q0.val.2
  have hb:=hLog z0 q0.val.1 q0.val.2 (fun b _=>hBaseAgree b)
  have h'=hLog z q0.val.1 q0.val.2 (by
    intro b hb
    apply hr
    rw [←h0]
    simpa [actualOldScalarFixedContourKeepEquiv432,actualOldScalarRootContourKeyEquiv432,←hread] using hb)
  rw [←h0]
  simpa [actualOldScalarContourKeepBetween432,actualOldScalarFixedContourKeepEquiv432,
    actualOldScalarRootContourKeyEquiv432,q0] using hb.symm.trans h'

theorem actualOldScalarSelectedNumericCompleteRead432(z:Chart)(i j:Slot M)
    (p:(P z0).Path i j)(hp:∀b∈ReadS z0 i j p,agree z b):
    (P z0).coef i j p=(P z).coef i j ((idS).shape z i j p):=by
  have hOld:∀b∈OldRead z0 i j p,agree z b:=fun b hb=>hp b (List.mem_append.mpr (Or.inl hb))
  have hExtra:∀b∈ExtraRead z0 i j p,agree z b:=fun b hb=>hp b (List.mem_append.mpr (Or.inr hb))
  rcases p with (((p|p)|p)|p)|p
  · exact actualOldStationaryScalarAveragedRDirectRead432 (B z0).located.Ustar (B z).located.Ustar
      (rUs z0) (hRawUs z) incOut Rout cutC s.L a keepRo i j p hExtra
  · apply congrArg (-(actualStationaryMeasuredUf incOut Rout:ℂ)* ·)
    exact actualOldStationaryScalarAveragedJDirectRead432 (B z0).located.Ustar (B z).located.Ustar
      (rUs z0) (hRawUs z) gaugeOut σout cutC s.L a keepJo i j p hExtra
  · exact actualOldScalarMappedContourNumericCompleteRead432 B z0 agree H keep0 lo hi hLog hBaseAgree z p.val hOld
  · apply congrArg ((actualStationaryMeasuredUf incOut Rout:ℂ)* ·)
    exact hCl z i j p hOld
  · apply congrArg ((-1:ℂ)* ·)
    exact actualOldStationaryScalarAveragedIDirectRead432 (oldX z0) (oldX z) rOld
      (fun e he=>hRawX z (e.1+cshift,e.2) he) incIn Rin gaugeIn σin cutF 1 a
      keepRi keepJi p.val.1 p.val.1 p.val.2 hExtra

end
end Step17Source.Occupied.Marked
