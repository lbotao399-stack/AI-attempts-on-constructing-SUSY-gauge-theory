import Step05ActualFirstSignedFlagIncidenceOwn432
import ActualOldSignedAffectedWitnessCount432

/-! Actual first physical inner H2 coarse face count. The actual
firstGeneratedSeedSites raw hard2 projected four corner set is
counted once, even with seams or repeated corner parents. The signed
coarse anchor uses the true existing bijection and six planes. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOwnerEnergyBinding851
  XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y" => NativeSite M.val
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "H" => ActualFirstSignedChannel432
local notation "idH" => actualFirstIdentityChannel432
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=RF)(B:=RB)(C:=C)(K:=K))
variable (Sf:Finset RF)(Sn:Finset RB)(Bad:Finset Y)
local notation "Sites" => firstGeneratedSeedSites N M L cutF cutN X idH id Sf Sn Bad
variable (r:ℝ)(A:ActualInnerComponent Sites r)(h:H)
local notation "Ac" => rawOwned (actualInnerMask Sites r A) (fun q:C=>actualOldSignedCoarseAnchor432 cutOut h q.1)

theorem actualFirstGeneratedSeedIncidentCard432(s:actualChosenSeeds Sf Sn Bad):
    (Sites s).card≤4:=by
  classical
  unfold firstGeneratedSeedSites
  rcases s.val with p|b
  · unfold firstFineIncident
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  · rcases b with b|y
    · unfold physicalNoiseIncident
      exact (Finset.card_insert_le _ _).trans (by simp)
    · simp

theorem actualFirstSignedInnerCoarseCount432(R:ℕ)(hR:2*r≤(R:ℝ)):
    Ac.card≤24*(2*R+1)^4*(actualInnerSeeds Sites r A).card:=by
  classical
  let S:=actualInnerSeeds Sites r A
  let U:=S.biUnion (fun s=>(Sites s).biUnion (actualOldSignedAffectedBall432 cutOut h R))
  have hsub:Ac⊆U:=by
    intro q hq
    obtain ⟨s,hs,y,hy,hd⟩:=(actualInnerMaskMem Sites r A _).mp (Finset.mem_filter.mp hq).2
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,
      Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by exact_mod_cast hd.trans hR⟩⟩⟩
  have hEach:∀s∈S,((Sites s).biUnion (actualOldSignedAffectedBall432 cutOut h R)).card≤24*(2*R+1)^4:=by
    intro s hs
    apply Finset.card_biUnion_le.trans
    have hh:=Finset.sum_le_sum (s:=Sites s) (fun y _=>actualOldSignedAffectedBallCard432 cutOut h R y)
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    exact hh.trans (by nlinarith [Nat.mul_le_mul_right (6*(2*R+1)^4)
      (actualFirstGeneratedSeedIncidentCard432 N M L cutF cutN X Sf Sn Bad s)])
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (by simpa [Finset.sum_const,mul_comm] using Finset.sum_le_sum (s:=S) hEach))

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedInnerCoarseCount432
