import ActualOldNativePhysicalContourJetCover432
/-! The genuine canonical same-level and mixed old physical contour
coefficient jet envelopes, with original Fourier coefficient, signed
route, actual mixed displacement and hit retained. No generic numerical
matrix chosen in place of the actual old row. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators ContDiff
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
local instance (p:Prop):Decidable p:=Classical.propDecidable p


variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeMixedContourJetEntry432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (U:E→Config N.val)(s:E)(R k:ℕ)(x:Site N.val)(y:Site M.val)
    (a b:HistDoubledTwo)(ca cb:Fin 3)
    (H J:LiftVector→ℝ)(hH:Summable (fun z=>H z*J z))
    (h0:∀z,0≤H z)(hJ:∀z,0≤J z)
    (hc:∀z,actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) z a b≤H z)
    (hpath:∀z,ContDiffAt ℝ k (fun v=>gaugeTransportEntry (U v) x
      (canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L
        (registeredResidue step.L step.hL x)) z)) ca cb) s)
    (hjet:∀z,‖iteratedFDeriv ℝ k (fun v=>gaugeTransportEntry (U v) x
      (canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L
        (registeredResidue step.L step.hL x)) z)) ca cb) s‖≤J z):
    ‖iteratedFDeriv ℝ k (fun v:E=>registeredOrdinaryMf S step row (U v) R x y a b ca cb) s‖≤
      ∑'z:LiftVector,if registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y then H z*J z else 0:=by
  unfold registeredOrdinaryMf actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient
  exact actualOldNativeCutContourJetCover432 U s x R k
    (fun z=>actualPhysicalFourierCoefficient (restrictActualRealMomentum
      (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)))) z a b)
    H J (fun z=>canonicalRoute (registeredMixedDisplacement step.L
      (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z))
    (fun z=>registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y) ca cb hH h0 hJ hc hpath hjet

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedContourJetEntry432
