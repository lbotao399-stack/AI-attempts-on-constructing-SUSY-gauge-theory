import Step05ActualFirstTrueSignedOwnerGeometry432
import ActualOldSignedNativeGroupFaceRead432

/-! Source candidate: first hard2 owner magnitude is the actual
same-output signed read, including the true Bad flag incidence.
No extra hard2 child multiplicity. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualInnerUnionMagnitude851 XuGap.ActualInnerUnionReserve851
  XuGap.ActualOutputBadMagnitudeCoverage851 XuGap.NativeSchwartz
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "H" => ActualFirstSignedChannel432
local notation "idH" => actualFirstIdentityChannel432
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=RF)(B:=RB)(C:=C)(K:=K))
variable (Sf:Finset RF)(Sn:Finset RB)(Bad:Finset(NativeSite M.val))
local notation "Sites" => firstGeneratedSeedSites N M L cutF cutN X idH id Sf Sn Bad
variable (r:ℝ)(hr:1≤r)(o:originalFullSeedComponent851 Sites r)

theorem actualFirstGeneratedOwnerSignedMagnitude432
    (hBad:Bad=actualOutputBadSites (X idH))
    (hShape:∀h q,(X h).cx q=q.1 ∧ (X h).cμ q=orderedFaceAxis q.2 0 ∧
      (X h).cν q=orderedFaceAxis q.2 1)
    (hTC:∀h,(X h).tc=(X idH).tc)
    (hV:∀h,(X h).V=actualOldOrdinarySignedNativeField432 M cutOut (X idH).V h)
    (h:H):
    ownedFlaggedMagnitude (X h) (actualInnerUnionMask Sites r o)
      (fun f=>actualOldSignedCoarseAnchor432 cutOut h f.1)=
    ownedFlaggedMagnitude (X idH) (actualInnerUnionMask Sites r o)
      (fun f=>toNativeSite f.1) := by
  have hFlag:∀s:actualChosenSeeds Sf Sn Bad,∀x:NativeSite M.val,
      s.val=Sum.inr (Sum.inr x)→Sites s={x}:=by
    intro s x hs
    unfold firstGeneratedSeedSites
    rw [hs]
    rfl
  exact actualOldRegisteredInputSignedOwnerMagnitude432 (X idH) (X h)
    Sf Sn Bad hBad Sites hFlag (hShape idH) (hShape h) r hr o cutOut h (hTC h) (hV h)

end Step17Source.Occupied.HardTwo
