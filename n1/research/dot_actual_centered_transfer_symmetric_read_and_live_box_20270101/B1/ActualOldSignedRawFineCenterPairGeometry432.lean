import ActualOldSignedNativeRawPhysicalRoute432
import ActualOldSignedRawInternalFaceCorners432
import OriginalActualRepairCompatiblePair851

/-! Exact actual old native fineCenter commutes with the
literal same signed axes in fine/coarse coordinate charts;
physical patch member endpoints then rebind the true
ordered raw path to the same RawGeo geometry. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldScaledNativeModMove432(L:ℕ)(hNM:N.val=L*M.val)(u v:ℤ)
    (h:(u:ZMod M.val)=(v:ZMod M.val)):
    ((L:ℤ)*u:ZMod N.val)=((L:ℤ)*v:ZMod N.val):=by
  obtain ⟨k,hk⟩: (M.val:ℤ)∣u-v:=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  refine ⟨k,?_⟩
  have hN:(N.val:ℤ)=(L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
  rw [hN]
  nlinarith only [hk]

theorem actualOldSignedNativeFineCenterMove432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)(y:Site M.val):
    actualOldSignedNativeOrientedStart432 cutF h (fineCenter L hL hNM y)=
      fineCenter L hL hNM (actualOldSignedNativeOrientedStart432 cutC h y):=by
  apply actualOldNativeSiteInjective432 (M:=N)
  funext j
  obtain ⟨i,rfl⟩:=h.1.surjective j
  have hc:=actualOldSignedOrientedCoord432 cutC h y i
  have hf:=actualOldSignedOrientedCoord432 cutF h (fineCenter L hL hNM y) i
  rw [hf]
  by_cases hs:h.2 i
  · rw [if_pos hs] at hc ⊢
    have he:((coord (actualOldSignedNativeOrientedStart432 cutC h y) (h.1 i)).val:ZMod M.val)=
      ((coord y i).val:ZMod M.val):=by simpa [toNativeSite] using hc
    have h0:=actualOldScaledNativeModMove432 (N:=N)(M:=M) L hNM
      ((coord (actualOldSignedNativeOrientedStart432 cutC h y) (h.1 i)).val:ℤ)
      ((coord y i).val:ℤ) (by exact_mod_cast he)
    simp only [toNativeSite,fineCenterCoord L hL hNM]
    simpa [Int.cast_mul] using h0.symm
  · rw [if_neg hs] at hc ⊢
    have he:((coord (actualOldSignedNativeOrientedStart432 cutC h y) (h.1 i)).val:ZMod M.val)=
      -((coord y i).val:ZMod M.val):=by simpa [toNativeSite] using hc
    have h0:=actualOldScaledNativeModMove432 (N:=N)(M:=M) L hNM
      ((coord (actualOldSignedNativeOrientedStart432 cutC h y) (h.1 i)).val:ℤ)
      (-(coord y i).val:ℤ) (by simpa using he)
    simp only [toNativeSite,fineCenterCoord L hL hNM]
    simpa [Int.cast_mul,Int.cast_neg] using h0.symm

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "Lift"=>(T.sites actualFirstIdentityChannel432).lift
variable (cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
variable (P:I≃I)(hLift:∀i,Lift(P i)=actualStationaryHLift h (Lift i))

/-- Actual geometric patch member (relative lifted offset),
with exact native signed fine and coarse centered roots.
Canonical paths here determine only endpoints, not numeric
gauge transports; reordering them is legal after equal net. -/
theorem actualOldSignedRawSharedMemberSite432(y:Site M.val)(i:I):
    actualOldSignedNativeOrientedStart432 cutF h
      (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (Lift i)))=
    endSigned (fineCenter step.L step.hL hNM (actualOldSignedNativeOrientedStart432 cutC h y))
      (canonicalRoute (Lift(P i))) :=by
  rw [actualOldSignedNativeRawRouteEnd432,actualOldSignedNativeFineCenterMove432 step.L step.hL hNM]
  have ha:canonicalRoute (Lift i)=actualOrderedLiftRoute (Equiv.refl _) (Lift i):=rfl
  rw [ha,actualOldSignedOrderedLiftRouteMove432,←hLift]
  exact actualOrderedRouteEndpoint _ _ _

/-- True original all-order raw pair on signed pulled field.
The transformed column of pair paths uses actual transformed
order and member endpoints from the same registered geometry.
This formula is for geometric raw Q; no frame gauge yet. -/
theorem actualOldSignedRawSharedPair432(U:Config N.val)(y:Site M.val)(i j:I)(o:FrameOrder):
    signedTransport (actualOldOrdinarySignedNativeField432 N cutF U h)
      (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (Lift i)))
      (actualOrderedLiftRoute o (Lift j-Lift i))=
    signedTransport U
      (endSigned (fineCenter step.L step.hL hNM (actualOldSignedNativeOrientedStart432 cutC h y))
        (canonicalRoute (Lift(P i))))
      (actualOrderedLiftRoute (actualOldSignedFrameOrderEquiv432 h o) (Lift(P j)-Lift(P i))):=by
  rw [actualOldSignedNativeRawTransport432,actualOldSignedRawSharedMemberSite432 T cutC h P hLift,
    actualOldSignedOrderedLiftRouteMove432]
  congr 1
  rw [hLift,hLift]
  funext k
  by_cases hs:h.2 (h.1.symm k) <;>
    simp [actualStationaryHLift,hs] <;> abel

end
end Step17Source.Occupied.Marked
