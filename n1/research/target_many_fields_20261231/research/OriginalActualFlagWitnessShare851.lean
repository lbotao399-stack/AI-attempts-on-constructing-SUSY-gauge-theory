import OriginalActualVeryLargeSeedPrice851
import OriginalActualOwnerSeedAbsorption851

/-! Original (10.12) actual output flag bounded sharing. Each literal
output flag has a true medium coarse plaquette or a genuinely very-large
fine/noise input witness in its original comparison box. The actual
fixed incidence count is consumed once, then the local positive
seed roster controls total physical seeds+flags. -/
namespace XuGap.ActualFlagWitnessShare851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851 ActualCompleteFineReserve851
 ActualNativeOwnerSeedCount851 ActualVeryLargeSeedPrice851 ActualOwnerSeedAbsorption851
open scoped BigOperators
noncomputable section
variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq C][DecidableEq Flag]{n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] in
theorem actualFlagSharedCount (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(G:Finset Flag)
    (_δf W δc T:ℝ)(Kinc:ℕ)(med:C→Finset Flag)(fine:F→Finset Flag)(noise:B→Finset Flag)
    (hT:X.t≤T)(hWT:W*X.t≤T)
    (hCover:G⊆((mediumSet X Ac δc).biUnion med)∪((veryFine X Af T).biUnion fine)∪((veryNoise X Ab T).biUnion noise))
    (hm:∀ q∈mediumSet X Ac δc,(med q).card≤Kinc)
    (hf:∀ p∈veryFine X Af T,(fine p).card≤Kinc)
    (hn:∀ b∈veryNoise X Ab T,(noise b).card≤Kinc):
    G.card≤Kinc*((mediumSet X Ac δc).card+(S X∩Af).card+(noiseSeedSet X Ab W).card):=by
  classical
  have hsubF:veryFine X Af T⊆S X∩Af:=by
    intro p hp
    have hp':p∈Af ∧ T<chord (X.fineGroup p):=Finset.mem_filter.mp hp
    exact Finset.mem_inter.mpr ⟨by simp [S,ActualFailedSelectorWitnessPrice851.strong,hT.trans_lt hp'.2],hp'.1⟩
  have hsubN:veryNoise X Ab T⊆noiseSeedSet X Ab W:=by
    intro p hp
    have hp':p∈Ab ∧ T<chord (X.noiseGroup p):=Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp'.1,hWT.trans hp'.2.le⟩
  have h₁:((mediumSet X Ac δc).biUnion med).card≤Kinc*(mediumSet X Ac δc).card:=by
    refine Finset.card_biUnion_le.trans ?_
    simpa [Finset.sum_const,mul_comm] using Finset.sum_le_sum hm
  have h₂:((veryFine X Af T).biUnion fine).card≤Kinc*(S X∩Af).card:=by
    refine Finset.card_biUnion_le.trans ?_
    have h:=Finset.sum_le_sum hf
    simp [Finset.sum_const,mul_comm] at h
    exact h.trans (Nat.mul_le_mul_left Kinc (Finset.card_le_card hsubF))
  have h₃:((veryNoise X Ab T).biUnion noise).card≤Kinc*(noiseSeedSet X Ab W).card:=by
    refine Finset.card_biUnion_le.trans ?_
    have h:=Finset.sum_le_sum hn
    simp [Finset.sum_const,mul_comm] at h
    exact h.trans (Nat.mul_le_mul_left Kinc (Finset.card_le_card hsubN))
  have hU:=Finset.card_union_le (s:=((mediumSet X Ac δc).biUnion med)∪((veryFine X Af T).biUnion fine)) (t:=((veryNoise X Ab T).biUnion noise))
  have hU' :=Finset.card_union_le (s:=((mediumSet X Ac δc).biUnion med)) (t:=((veryFine X Af T).biUnion fine))
  have hG:=Finset.card_le_card hCover
  rw [Nat.mul_add,Nat.mul_add]
  omega

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] [DecidableEq Flag] in
theorem actualTotalSeedShare (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(G:Finset Flag)
    (δf W δc:ℝ)(Kinc:ℕ)
    (hG:G.card≤Kinc*((mediumSet X Ac δc).card+(S X∩Af).card+(noiseSeedSet X Ab W).card)):
    (weakFineSet X Af δf).card+(S X∩Af).card+(noiseSeedSet X Ab W).card+G.card≤
      (Kinc+1)*rootCount X Af Ab Ac δf W δc:=by
  unfold rootCount
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at *
  omega

end
end XuGap.ActualFlagWitnessShare851
#print axioms XuGap.ActualFlagWitnessShare851.actualFlagSharedCount
#print axioms XuGap.ActualFlagWitnessShare851.actualTotalSeedShare
