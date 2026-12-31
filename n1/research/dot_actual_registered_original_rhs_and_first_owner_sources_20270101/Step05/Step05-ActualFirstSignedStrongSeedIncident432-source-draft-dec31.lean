import Step05ActualFirstSignedTypedSeedCountAssembly432
import Step05ActualFirstPhysicalInnerOwnerStrongClosure432

/-! Actual strong raw fine face in one signed channel rebinds to
the original identity physical selected Sf, with its true signed
oriented anchor already among that seed's actual compound incident
sites. Uses intact original small profile only at required labels,
not a global omission assumption. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualCompleteFineReserve851 XuGap.ActualFailedSelectorWitnessPrice851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)(cutFine:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
variable {C K:Type}[Fintype C][Fintype K][DecidableEq C]
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=RF)(B:=RB)(C:=C)(K:=K))
local notation "idH" => actualFirstIdentityChannel432
variable (Sf:Finset RF)(Sn:Finset RB)(Bad:Finset(NativeSite M.val))
local notation "Sites" => firstGeneratedSeedSites N M L cutFine cutN X idH id Sf Sn Bad

theorem actualFirstSignedStrongSeedIncident432 (center:Paper.Lattice N)(h:H)(q:RF)
    (hFShape:∀h q,(X h).fx q=q.1 ∧ (X h).fμ q=orderedFaceAxis q.2 0 ∧ (X h).fν q=orderedFaceAxis q.2 1)
    (hU:(X h).U=actualFirstRawSignedNativeField432 N cutFine center h (X idH).U)
    (ht:(X h).t=(X idH).t)(ht0:0<(X idH).t)
    (δ:ℝ)(hδ:2*δ<1)
    (hSmall:(actualFirstRawSignedFaceEquiv432 N cutFine center h q)∉Sf→
      chord ((X idH).fineGroup (actualFirstRawSignedFaceEquiv432 N cutFine center h q))≤2*δ*(X idH).t)
    (hstrong:(X h).t<chord ((X h).fineGroup q)):
    ∃s:actualChosenSeeds Sf Sn Bad,
      actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN cutFine center h q∈Sites s:=by
  let p:=actualFirstRawSignedFaceEquiv432 N cutFine center h q
  have hstrong0:(X idH).t<chord ((X idH).fineGroup p):=by
    simpa [p,ht,actualFirstRegisteredRawSignedChord432 N M L cutN cutFine X center h hFShape hU] using hstrong
  have hp:p∈Sf:=by
    by_contra hn
    have hh:=hSmall hn
    have hb:2*δ*(X idH).t<(X idH).t:=by nlinarith
    exact (not_lt_of_ge (hh.trans hb.le)) hstrong0
  let s:actualChosenSeeds Sf Sn Bad:=⟨Sum.inl p,by simp [actualChosenSeeds,hp]⟩
  have hh:=actualFirstRawSignedAnchorIncident432 N M L cutN cutFine center h q
  obtain ⟨hx,hi,hj⟩:=hFShape idH p
  exact ⟨s,by simpa [s,p,firstGeneratedSeedSites,componentFineFace,hx,hi,hj] using hh⟩

end
end Step17Source.Occupied.HardTwo
