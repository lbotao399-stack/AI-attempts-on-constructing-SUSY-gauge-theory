import ActualCorrectedPostFlatLabelZeroJan02
import ActualCorrectedOutputSclUnmaskedJan02
import ActualOldStationaryScalarPairPhysicalRead432

/-! Source-specific flat zero of the literal unit/scalar leaves.
No assumption on measured scalar tensor or trial fit. The
imported sign/vector and stored classical factor declarations
must replay on actual dependency DAG. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap ActualFiniteSU2OverlapU01 ActualPhysicalFlatSymbolEntry851
  ActualNativeCanonicalLiftPath851 ActualNativeCurvatureChord851
  ActualNativeSignedRootedPredictor851 ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩

theorem actualCorrectedBasedIdentityZeroJan02
    (u:Paper.Lattice N)(p:ActualStationaryBasedCurvature)(c:Fin 3):
    actualStationaryBasedValue (fun _=>1) u p c=0:=by
  unfold actualStationaryBasedValue
  rw [actualCorrectedPaperTransportIdentityJan02,
    actualCorrectedPaperCurvatureIdentityJan02]
  simp

theorem actualCorrectedUnitPairFlatZeroJan02
    (hs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (u:Paper.Lattice N)(p:ActualStationaryFirstUnitKey):
    actualOldStationaryHistoryUnitPairValue432 hs σ (fun _=>1) u p=0:=by
  simp [actualOldStationaryHistoryUnitPairValue432,actualCorrectedBasedIdentityZeroJan02]

theorem actualCorrectedNativePlaquetteOneJan02
    (x:Site M.val)(i j:Fin 4):plaquetteGroup (fun _=>1) x i j=1:=by
  simp [plaquetteGroup]

theorem actualCorrectedNativeFaceZeroJan02
    (x:Site M.val)(i j:Fin 4)(c:Fin 3):faceK (fun _=>1) x i j c=0:=by
  simp [faceK,actualCorrectedNativePlaquetteOneJan02,curvature]

theorem actualCorrectedNativeEllColumnFlatZeroJan02
    (F:FlatSymbol HistTwo HistTwo)(p:RegisteredFace M.val)
    (q:ActualOldNativeEllColumn432)(c:Fin 3):
    actualOldNativeEllColumnValue432 F (fun _=>1) p q c=0:=by
  simp [actualOldNativeEllColumnValue432,actualCorrectedNativeFaceZeroJan02]

theorem actualCorrectedSignedNativeOneJan02
    (cut:Paper.Lattice M)(h:ActualFirstSignedChannel432):
    actualOldOrdinarySignedNativeField432 M cut (fun _=>1) h=fun _=>1:=by
  funext e
  unfold actualOldOrdinarySignedNativeField432
  split <;> simp

variable {Read J:Type}[Fintype J][Nonempty J][DecidableEq J]
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C" => S.template.common
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 C.gaugeStep)

theorem actualCorrectedSclDirectFlatZeroJan02(h:ActualFirstSignedChannel432)
    (p:RegisteredFace M.val):
    actualCorrectedSclUnmaskedDirectJan02 S (fun _=>1) h p=0:=by
  simp [actualCorrectedSclUnmaskedDirectJan02,actualCorrectedSignedNativeOneJan02,
    actualCorrectedNativePlaquetteOneJan02,chord]

theorem actualCorrectedSclPairFlatZeroJan02(h:ActualFirstSignedChannel432)
    (p:RegisteredFace M.val)(q q':ActualOldNativeEllColumn432):
    actualCorrectedSclUnmaskedPairJan02 S (fun _=>1) h p q q'=0:=by
  simp [actualCorrectedSclUnmaskedPairJan02,actualCorrectedSignedNativeOneJan02,
    actualCorrectedNativeEllColumnFlatZeroJan02]

/-- Stored C3/C4 complete products each have actual based
curvature factors, zero at identity. Their imported literal
product definitions must unfold (not inferred from signed
sum of the canonical bank). -/
theorem actualCorrectedStoredC3UnitFlatZeroJan02
    (r:ActualOrdinaryClassicalC3Record M):
    actualOldPriorC3UnitValue432 r (fun _=>1)=0:=by
  simp [actualOldPriorC3UnitValue432,actualCorrectedBasedIdentityZeroJan02,
    actualCorrectedPaperTransportIdentityJan02,actualCorrectedPaperCurvatureIdentityJan02]

theorem actualCorrectedStoredC4UnitFlatZeroJan02
    (r:ActualOrdinaryClassicalC4Record M):
    actualOldPriorC4UnitValue432 r (fun _=>1)=0:=by
  simp [actualOldPriorC4UnitValue432,actualCorrectedBasedIdentityZeroJan02,
    actualCorrectedPaperTransportIdentityJan02,actualCorrectedPaperCurvatureIdentityJan02]

theorem actualCorrectedSclAllFlatZeroJan02(k:ActualOldOutputSclKey432 M):
    actualCorrectedSclUnmaskedValueJan02 S meshes (fun _=>1) k=0:=by
  rcases k with (⟨h,p⟩|⟨h,p,q,q'⟩)|(k|k)
  · simp [actualCorrectedSclUnmaskedValueJan02,actualCorrectedSclDirectFlatZeroJan02]
  · simp [actualCorrectedSclUnmaskedValueJan02,actualCorrectedSclPairFlatZeroJan02]
  · simp [actualCorrectedSclUnmaskedValueJan02,actualNativeFieldToPaper,
      actualCorrectedStoredC3UnitFlatZeroJan02]
  · simp [actualCorrectedSclUnmaskedValueJan02,actualNativeFieldToPaper,
      actualCorrectedStoredC4UnitFlatZeroJan02]

end
end Step17Source.Occupied.Marked
