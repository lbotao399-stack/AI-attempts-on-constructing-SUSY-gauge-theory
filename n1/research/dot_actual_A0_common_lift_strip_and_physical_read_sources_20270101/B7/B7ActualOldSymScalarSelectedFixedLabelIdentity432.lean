import ActualOldCumulativeGraphScalarHeldFamily432
import ActualOldHistorySymLiteralTrialFlatContourRead432

/-! Exact scalar SELECTED structural identity. One fixed actual
contour keep is mapped through the literal root path equivalence.
R,J,Iin have true fixed physical root keys from the measured
history. Scl retains its own complete raw physical path identity;
no contour coefficient equality on arbitrary unrelated reads.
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

def actualOldScalarRootContourKeyEquiv432(z:Chart):
    ActualOrdinaryCompressionLogKey (B z0)≃ActualOrdinaryCompressionLogKey (B z):=
  Equiv.sigmaCongrRight (fun i=>(H z).atZero.shape i i)

def actualOldScalarFixedContourKeep432(z:Chart):Finset (ActualOrdinaryCompressionLogKey (B z)):=
  keep0.map (actualOldScalarRootContourKeyEquiv432 B z0 agree H z).toEmbedding

/-- If an existing actual selected base keep is prescribed,
take its inverse image through the true base-to-base root
shape. The forward image recovers exactly that same base keep.
This is structural relabeling, not a new finite truncation. -/
def actualOldScalarContourAnchorForBase432
    (base:Finset (ActualOrdinaryCompressionLogKey (B z0))):
    Finset (ActualOrdinaryCompressionLogKey (B z0)):=
  base.map (actualOldScalarRootContourKeyEquiv432 B z0 agree H z0).symm.toEmbedding

theorem actualOldScalarContourAnchorForBase_exact432
    (base:Finset (ActualOrdinaryCompressionLogKey (B z0))):
    actualOldScalarFixedContourKeep432 B z0 agree H
      (actualOldScalarContourAnchorForBase432 B z0 agree H base) z0=base:=by
  classical
  ext p
  simp [actualOldScalarContourAnchorForBase432,actualOldScalarFixedContourKeep432]

def actualOldScalarFixedContourKeepEquiv432(z:Chart):
    keep0≃actualOldScalarFixedContourKeep432 B z0 agree H keep0 z:=by
  classical
  let e:=actualOldScalarRootContourKeyEquiv432 B z0 agree H z
  exact
    {toFun:=fun p=>⟨e p.val,Finset.mem_map.mpr ⟨p.val,p.property,rfl⟩⟩
     invFun:=fun q=>⟨e.symm q.val,by
       obtain ⟨p,hp,he⟩:=Finset.mem_map.mp q.property
       simpa [←he] using hp⟩
     left_inv:=fun p=>Subtype.ext (e.symm_apply_apply p.val)
     right_inv:=fun p=>Subtype.ext (e.apply_symm_apply p.val)}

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
/-- Even at the base chart H may use a nontrivial shape
automorphism. Fix the actual base image and transport between
the two mapped keeps via the common original anchor keep. -/
def actualOldScalarContourKeepBetween432(z:Chart):K z0≃K z:=
  (actualOldScalarFixedContourKeepEquiv432 B z0 agree H keep0 z0).symm.trans
    (actualOldScalarFixedContourKeepEquiv432 B z0 agree H keep0 z)

/-- Transport through one original base anchor, even if
the structural base-to-base equivalence is not definally
identity. Its exact read/weight equalities suffice. -/
theorem actualOldScalarContourKeepBetweenWeight432(z:Chart)(p:K z0):
    let q:=actualOldScalarContourKeepBetween432 B z0 agree H keep0 z p
    ((B z).contour.bank 0).weight q.val.1 q.val.1 q.val.2=
      ((B z0).contour.bank 0).weight p.val.1 p.val.1 p.val.2:=by
  let q0:keep0:=(actualOldScalarFixedContourKeepEquiv432 B z0 agree H keep0 z0).symm p
  have h0:actualOldScalarFixedContourKeepEquiv432 B z0 agree H keep0 z0 q0=p:=
    (actualOldScalarFixedContourKeepEquiv432 B z0 agree H keep0 z0).apply_symm_apply p
  rw [←h0]
  simpa [actualOldScalarContourKeepBetween432,q0,actualOldScalarFixedContourKeepEquiv432,
    actualOldScalarRootContourKeyEquiv432] using
    ((H z).atZero.sameWeight q0.val.1 q0.val.1 q0.val.2).symm.trans
      ((H z0).atZero.sameWeight q0.val.1 q0.val.1 q0.val.2)

theorem actualOldScalarContourKeepBetweenReads432(z:Chart)(p:K z0):
    let q:=actualOldScalarContourKeepBetween432 B z0 agree H keep0 z p
    ((B z).contour.bank 0).reads q.val.1 q.val.1 q.val.2=
      ((B z0).contour.bank 0).reads p.val.1 p.val.1 p.val.2:=by
  let q0:keep0:=(actualOldScalarFixedContourKeepEquiv432 B z0 agree H keep0 z0).symm p
  have h0:actualOldScalarFixedContourKeepEquiv432 B z0 agree H keep0 z0 q0=p:=
    (actualOldScalarFixedContourKeepEquiv432 B z0 agree H keep0 z0).apply_symm_apply p
  rw [←h0]
  simpa [actualOldScalarContourKeepBetween432,q0,actualOldScalarFixedContourKeepEquiv432,
    actualOldScalarRootContourKeyEquiv432] using
    ((H z).atZero.sameReads q0.val.1 q0.val.1 q0.val.2).symm.trans
      ((H z0).atZero.sameReads q0.val.1 q0.val.1 q0.val.2)

def actualOldScalarContourLogShape432(z:Chart)(i j:Slot M):
    (actualOrdinaryCompressionLogPath s (B z0) cutC lo hi (K z0)).Path i j≃
      (actualOrdinaryCompressionLogPath s (B z) cutC lo hi (K z)).Path i j:=by
  let e:=actualOldScalarContourKeepBetween432 B z0 agree H keep0 z
  -- The root coordinate is unchanged by each sigma transport.
  have hroot:∀p:K z0,(e p).val.1=p.val.1:=by
    intro p
    rfl
  exact e.subtypeEquiv (fun p=>by rw [hroot])

def actualOldScalarSelectedStructuralShape432(z:Chart)(i j:Slot M):
    (P z0).Path i j≃(P z).Path i j:=
  Equiv.sumCongr
    (Equiv.sumCongr
      (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _))
        (actualOldScalarContourLogShape432 B z0 agree H keep0 s cutC lo hi z i j))
      (uCl z i j))
    (Equiv.refl _)

/-- Each actual scalar path retains its original normalization,
root, signed role and read list. The actual contour transport
uses the same raw anchor and no new finite truncation. -/
def actualOldScalarSelectedFixedLabelIdentity432:
    ActualOldScalarHeldLabelIdentity432 B z0 s cutF cutC gaugeIn gaugeOut σin σout
      incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo K Scl rX rUs rCl where
  shape:=actualOldScalarSelectedStructuralShape432 B z0 agree H keep0 s cutF cutC gaugeIn gaugeOut
    σin σout incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo Scl uCl
  weight z i j p:=by
    rcases p with (((p|p)|p)|p)|p
    · rfl
    · rfl
    · exact actualOldScalarContourKeepBetweenWeight432 B z0 agree H keep0 z p.val
    · exact wCl z i j p
    · rfl
  reads z i j p:=by
    rcases p with (((p|p)|p)|p)|p
    · simp [actualOldCumulativeScalarSelectedReads432,actualOldOrdinaryCumulativeScalarReads432,
        actualOldScalarSelectedStructuralShape432,hUs]
    · simp [actualOldCumulativeScalarSelectedReads432,actualOldOrdinaryCumulativeScalarReads432,
        actualOldScalarSelectedStructuralShape432,hUs]
    · exact actualOldScalarContourKeepBetweenReads432 B z0 agree H keep0 z p.val
    · exact qCl z i j p
    · simp [actualOldCumulativeScalarSelectedReads432,actualOldOrdinaryCumulativeScalarReads432,
        actualOldOrdinaryIncomingScalarReads432,actualOldScalarSelectedStructuralShape432,hX]

end
end Step17Source.Occupied.Marked
