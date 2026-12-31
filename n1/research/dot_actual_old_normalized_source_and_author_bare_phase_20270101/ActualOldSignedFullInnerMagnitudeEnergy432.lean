import ActualOldRegisteredPacketMagnitudeOwned432
import OriginalActualInnerUnionMagnitude851

/-! Actual original signed owner full inner energy retains the
same physical distinct output-face magnitude in every channel,
not a separate magnitude for each signed row. The local raw
supplier is the actual typed H2 inner owner, with its true
oriented start map. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualInnerUnionReserve851 XuGap.ActualInnerUnionMagnitude851
  XuGap.ActualOutputBadMagnitudeCoverage851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualOwnerEnergyBinding851 XuGap.ActualSeedOwnerCardinality851
  XuGap.ActualInnerOwnerRefinement851 XuGap.NativeSchwartz
open scoped BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
variable {n:ℕ}[NeZero n]
variable {F B K:Type}[Fintype F][Fintype B][Fintype K][DecidableEq F][DecidableEq B]
local notation "H" => ActualFirstSignedChannel432
local notation "C" => RegisteredFace N.val
local notation "Y" => NativeSite N.val
local notation "I" => Input (n:=n)(m:=N.val)(F:=F)(B:=B)(C:=C)(K:=K)

theorem actualOldSignedFullInnerMagnitudeEnergy432
    (X0:I)(X:H→I)
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset Y)
    (hBad:Bad=actualOutputBadSites X0)
    (sites:actualChosenSeeds Sf Sn Bad→Finset Y)
    (hFlag:∀s:actualChosenSeeds Sf Sn Bad,∀x:Y,
      s.val=Sum.inr (Sum.inr x)→sites s={x})
    (hX0:∀q,X0.cx q=q.1 ∧ X0.cμ q=orderedFaceAxis q.2 0 ∧ X0.cν q=orderedFaceAxis q.2 1)
    (hX:∀h q,(X h).cx q=q.1 ∧ (X h).cμ q=orderedFaceAxis q.2 0 ∧
      (X h).cν q=orderedFaceAxis q.2 1)
    (r:ℝ)(hr:1≤r)(O:originalFullSeedComponent851 sites r)
    (cut:Paper.Lattice N)(ht:∀h,(X h).t=X0.t)(htc:∀h,(X h).tc=X0.tc)
    (hV:∀h,(X h).V=actualOldOrdinarySignedNativeField432 N cut X0.V h)
    (fine:H→F→Y)(noise:H→B→Y)(compl:H→K→Y)
    (c μ:ℝ)
    (hLocal:∀h A,A∈actualInnerOwnersOfFull sites r O→
      c*(X h).t^2*((actualInnerSeeds sites r A).card:ℝ)+
        μ*(X h).t*ownedFlaggedMagnitude (X h) (actualInnerMask sites r A)
          (fun f=>actualOldSignedCoarseAnchor432 cut h f.1)≤
      rawOwnedEnergy (actualInnerMask sites r A) (fine h) (noise h)
        (fun f=>actualOldSignedCoarseAnchor432 cut h f.1) (compl h) (X h).eval):
    ∀h,c*X0.t^2*(nativeOwnerCount sites r O:ℝ)+
      μ*X0.t*ownedFlaggedMagnitude X0 (actualInnerUnionMask sites r O) (fun f=>toNativeSite f.1)≤
      rawOwnedEnergy (actualInnerUnionMask sites r O) (fine h) (noise h)
        (fun f=>actualOldSignedCoarseAnchor432 cut h f.1) (compl h) (X h).eval:=by
  intro h
  have hf:=actualFullInnerRawReserveMagnitude (X h) sites r (by linarith) O
    (fine h) (noise h) (fun f=>actualOldSignedCoarseAnchor432 cut h f.1) (compl h)
    c μ (hLocal h)
  rw [ht h,actualOldRegisteredInputSignedOwnerMagnitude432 X0 (X h) Sf Sn Bad hBad
    sites hFlag hX0 (hX h) r hr O cut h (htc h) (hV h)] at hf
  exact hf

/-- Actual fixed inner reserve spends cAnn count to pay the
annulus Loss; the same physical magnitude is retained. E is
the original owner numerical inner lower, not a second bank. -/
theorem actualOldSignedInnerMagnitudeReserveSplit432
    (t cnt mag c cAnn μ Loss:ℝ)
    (hAnn:Loss≤cAnn*t^2*cnt):
    c*t^2*cnt+μ*t*mag≤((c+cAnn)*t^2*cnt+μ*t*mag)-Loss:=by
  linarith

end Step17Source.Occupied.Marked
