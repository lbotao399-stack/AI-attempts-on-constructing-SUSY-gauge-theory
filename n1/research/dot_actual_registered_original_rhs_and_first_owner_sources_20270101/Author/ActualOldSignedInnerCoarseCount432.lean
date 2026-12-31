import ActualOldSignedInnerChosenCount432
import ActualOldSignedAffectedWitnessCount432

/-! Actual physical H2 inner coarse-face inventory, not the entire
period. Every actual assigned oriented anchor lies within 2r of one
true incident point of an actual chosen seed in this inner owner;
each seed has at most four physical incident parent points.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOwnerEnergyBinding851
  XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y" => NativeSite M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
variable (X:Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val))
variable (L:ℕ)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Y)
local notation "sites" => generatedSeedSites X L (fun x=>x) Sf Sn Bad
variable (r:ℝ)(A:ActualInnerComponent sites r)
variable (cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
local notation "Ac" => rawOwned (actualInnerMask sites r A) (fun q:C=>actualOldSignedCoarseAnchor432 cutC h q.1)

theorem actualOldGeneratedSeedIncidentCard432(s:actualChosenSeeds Sf Sn Bad):
    (sites s).card≤4:=by
  classical
  unfold generatedSeedSites
  rcases s.val with p|b
  · unfold physicalFineIncident
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  · rcases b with b|y
    · unfold physicalNoiseIncident
      exact (Finset.card_insert_le _ _).trans (by simp)
    · simp

theorem actualOldSignedInnerCoarseCount432(R:ℕ)(hR:2*r≤(R:ℝ)):
    Ac.card≤24*(2*R+1)^4*(actualInnerSeeds sites r A).card:=by
  classical
  let S:=actualInnerSeeds sites r A
  let U:=S.biUnion (fun s=>(sites s).biUnion (actualOldSignedAffectedBall432 cutC h R))
  have hsub:Ac⊆U:=by
    intro q hq
    obtain ⟨s,hs,y,hy,hd⟩:=(actualInnerMaskMem sites r A _).mp (Finset.mem_filter.mp hq).2
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,
      Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by exact_mod_cast hd.trans hR⟩⟩⟩
  have hEach:∀s∈S,((sites s).biUnion (actualOldSignedAffectedBall432 cutC h R)).card≤24*(2*R+1)^4:=by
    intro s hs
    apply Finset.card_biUnion_le.trans
    have hh:=Finset.sum_le_sum (s:=sites s) (fun y _=>actualOldSignedAffectedBallCard432 cutC h R y)
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    exact hh.trans (by nlinarith [Nat.mul_le_mul_right (6*(2*R+1)^4)
      (actualOldGeneratedSeedIncidentCard432 X L Sf Sn Bad s)])
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (by simpa [Finset.sum_const,mul_comm] using Finset.sum_le_sum (s:=S) hEach))
end
end Step17Source.Occupied.Marked
