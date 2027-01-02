import ActualOldNativeSignedStoredField432
import ActualOldSignedPhysicalMidpointWindowCovariance432
import ActualOldNativeSignedAffineCoordinateInverse432
import ActualOldNativeAllChannelGeneratedSelectors432
import ActualOldNativeAllChannelCopiedAffineRows432
import ActualOldSignedPhysicalFaceIncident432

/-! Actual paper/native physical signed column coordinate seam.
Source candidate until the original dependency closure is replayed.
No independent gauge model, fit, color basis or chosen support. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualFirstSignedChannel432

theorem actualNativePaperSignedSiteJan02(cut:Paper.Lattice N)(h:H)(x:Site N.val):
    actualOldSignedNativeOrientedStart432 cut h x=actualOldNativeAffineSignedSite432 h x:=by
  apply actualOldNativeSiteInjective432
  funext j
  obtain ⟨i,rfl⟩:=h.1.surjective j
  rw [actualOldSignedOrientedCoord432]
  unfold actualOldNativeAffineSignedSite432
  rw [fromNativeSiteCoord]
  simp

theorem actualNativePaperSignedStoredJan02(cut:Paper.Lattice N)(h:H)(e:Link N.val):
    actualOldOrdinarySignedNativeStored432 cut h e=actualOldNativeAffineSignedStored432 h e:=by
  apply Prod.ext
  · rw [actualOldNativeSignedStoredStartRetreat432,actualNativePaperSignedSiteJan02] <;> rfl
  · rw [actualOldSignedNativeStoredAxis432] <;> rfl

theorem actualNativePaperSignedStoredInvJan02(cut:Paper.Lattice N)(h:H)(e:Link N.val):
    actualOldOrdinarySignedNativeStoredInv432 cut h e=actualOldNativeAffineSignedStoredInv432 h e:=by
  let q:=actualOldOrdinarySignedNativeStoredInv432 cut h e
  have hq:actualOldNativeAffineSignedStored432 h q=e:=by
    rw [←actualNativePaperSignedStoredJan02 cut h]
    exact actualOldOrdinarySignedNativeStoredInv_right432 cut h e
  change q=actualOldNativeAffineSignedStoredInv432 h e
  calc
    q=actualOldNativeAffineSignedStoredInv432 h (actualOldNativeAffineSignedStored432 h q):=
      (actualOldNativeAffineSignedStoredInvLeft432 h q).symm
    _=_:=by rw [hq]

theorem actualNativePaperSignedFieldJan02(cut:Paper.Lattice N)(h:H)(U:Config N.val):
    actualOldOrdinarySignedNativeField432 N cut U h=actualOldNativeAffineSignedField432 U h:=by
  funext e
  rw [actualOldNativeSignedStoredValue432,actualNativePaperSignedStoredJan02] <;> rfl

theorem actualNativePaperInverseColorJan02(u:SU2)(a b:Fin 3):
    (Paper.adjoint ((HeldHaar.ownerLink u)⁻¹) a b).re=adjColor (u⁻¹) a b:=by
  have h:sourceLink ((HeldHaar.ownerLink u)⁻¹)=u⁻¹:=by
    change HeldHaar.ownerSourceMulEquiv
      ((HeldHaar.ownerSourceMulEquiv.symm u)⁻¹)=u⁻¹
    rw [map_inv,MulEquiv.apply_symm_apply]
  have hc:=color_equal ((HeldHaar.ownerLink u)⁻¹) a b
  rw [h] at hc
  simpa using (congrArg Complex.re hc).symm

theorem actualNativePaperPhysicalColumnJan02(cut:Paper.Lattice N)(h:H)(U:Config N.val)
    (D:(Link N.val×Fin 3)→ℝ)(q:Link N.val×Fin 3):
    actualOldOrdinaryPhysicalColumn432 U cut h D q=actualOldNativeAffinePhysicalColumn432 U h D q:=by
  unfold actualOldOrdinaryPhysicalColumn432 actualOldOrdinarySignedInputColor432
    actualOldNativeAffinePhysicalColumn432
  simp only [actualNativePaperSignedStoredInvJan02,actualNativePaperInverseColorJan02]

theorem actualNativePaperPhysicalFinePotentialJan02(cutF:Paper.Lattice N)(h:H)
    (cut:ℕ)(f:RegisteredFace N.val):
    actualOldOrdinaryPhysicalFinePotential432 cutF h cut f=
      actualOldNativeAffinePhysicalFinePotential432 h cut f:=by
  have he:actualOldOrdinarySignedNativeStored432 cutF h=actualOldNativeAffineSignedStored432 h:=
    funext (actualNativePaperSignedStoredJan02 cutF h)
  unfold actualOldOrdinaryPhysicalFinePotential432 actualOldNativeAffinePhysicalFinePotential432
  rw [he] <;> rfl

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (cutF:Paper.Lattice N)(V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (Tn:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
-- Actual literalT0Receipt supplies this equality after instantiation.
variable (hTable:∀h:H,T.sites h=actualOldNativeAffineChosenTable432 (hNM:=hNM) Tn V h)
-- Literal copied field equality in identity implies all-H through exact signed pull.
variable (hCopy:actualOldOrdinaryCopiedField432 N step.L V=centeredReplica (n:=N.val) step.L V)

theorem actualNativePaperActualBondJan02(h:H)(e:Link M.val):
    T.bond h e=actualOldNativeAffineChosenBond432 (hNM:=hNM) Tn V h e:=by
  unfold ActualOldOrdinarySharedReferenceTable432.bond actualOldNativeAffineChosenBond432
  rw [hTable h]

theorem actualNativePaperCopiedSignedJan02(h:H):
    actualOldOrdinarySignedCopyNative432 step cutF V h=
      actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h:=by
  change actualOldOrdinarySignedNativeField432 N cutF
    (actualOldOrdinaryCopiedField432 N step.L V) h=_
  rw [actualNativePaperSignedFieldJan02,hCopy]

theorem actualNativePaperPhysicalDFJan02(h:H)(f:RegisteredFace N.val)(c:Fin 3)
    (q:Link N.val×Fin 3):
    actualOldAllChannelPhysicalDF432 (step:=step)(cutF:=cutF)(V:=V) h f c q=
      actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q:=by
  unfold actualOldAllChannelPhysicalDF432 actualOldNativeAllChannelPhysicalDF432
  rw [actualNativePaperPhysicalColumnJan02,hCopy,
    actualNativePaperCopiedSignedJan02 cutF V hCopy h]

theorem actualNativePaperPhysicalDQJan02(h:H)(e:Link M.val)(c:Fin 3)
    (q:Link N.val×Fin 3):
    T.physicalDQ h e c q=
      actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) Tn V h e c q:=by
  unfold ActualOldOrdinarySharedReferenceTable432.physicalDQ
    ActualOldOrdinarySharedReferenceTable432.referenceDQ actualOldNativeAllChannelPhysicalDQ432
  rw [actualNativePaperPhysicalColumnJan02,hCopy,
    actualNativePaperCopiedSignedJan02 cutF V hCopy h,
    actualNativePaperActualBondJan02 cutF V T Tn hTable h e]

theorem actualNativePaperPhysicalNoisePotentialJan02(h:H)(e:Link M.val):
    T.physicalDQReads h e=
      actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) Tn V h e:=by
  unfold ActualOldOrdinarySharedReferenceTable432.physicalDQReads
    ActualOldOrdinarySharedReferenceTable432.referenceDQReads
    actualOldNativeAffinePhysicalNoisePotential432 actualOldDirectReferenceDQReads432
  rw [actualNativePaperActualBondJan02 cutF V T Tn hTable h e]
  have he:actualOldOrdinarySignedNativeStored432 cutF h=actualOldNativeAffineSignedStored432 h:=
    funext (actualNativePaperSignedStoredJan02 cutF h)
  rw [he]

variable {Seed:Type}[Fintype Seed]
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
theorem actualNativePaperSelectFineJan02(cut:ℕ)(h:H)(f:RegisteredFace N.val):
    actualOldOrdinarySelectFine432 (step:=step)(cutF:=cutF) sites r tree cut h f=
      actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut h f:=by
  unfold actualOldOrdinarySelectFine432 actualOldNativeAffineSelectFine432
  have he:actualOldOrdinaryPhysicalFinePotential432 cutF h cut=
      actualOldNativeAffinePhysicalFinePotential432 h cut:=
    funext (actualNativePaperPhysicalFinePotentialJan02 cutF h cut)
  rw [he]

theorem actualNativePaperSelectNoiseJan02(h:H)(e:Link M.val):
    actualOldOrdinarySelectNoise432 T sites r tree h e=
      actualOldNativeAffineSelectNoise432 (hNM:=hNM) Tn V sites r tree h e:=by
  unfold actualOldOrdinarySelectNoise432 actualOldNativeAffineSelectNoise432
  have he:T.physicalDQReads h=actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) Tn V h:=
    funext (actualNativePaperPhysicalNoisePotentialJan02 cutF V T Tn hTable h)
  rw [he]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePaperSignedSiteJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperSignedStoredJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperSignedStoredInvJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperSignedFieldJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperInverseColorJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperPhysicalColumnJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperPhysicalFinePotentialJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperActualBondJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperCopiedSignedJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperPhysicalDFJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperPhysicalDQJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperPhysicalNoisePotentialJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperSelectFineJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperSelectNoiseJan02
