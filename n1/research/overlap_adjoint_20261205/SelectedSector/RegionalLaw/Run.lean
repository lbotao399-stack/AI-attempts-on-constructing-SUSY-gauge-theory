import RegionalLaw.Literal

/-! A physical run is generated exclusively by admissible literal T0 transfers and composition. The intermediate plaquette set must be exactly the one on which the next bound is evaluated. -/
namespace XuGap.RegionalLaw
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualOldReverseRawTaggedPredictor432
open ActualFrameCompletedProjector851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open PhysicalComparison (bonds previous)
open PatchGap (Plaquette)

inductive Run : ℕ → {n m : ℕ} → (Config n → Config m → ℝ) →
    Finset (Plaquette n) → Finset (Plaquette m) → ℝ → ℝ → ℝ → Prop where
  | one {M : ℕ+} (step : ActualOrdinaryHistoryStep) [NeZero step.L]
      (order : Site M.val → FrameOrder)
      (z : Site M.val → FrameVec (ActualOldNativeT0Label432 step.L step.J))
      (δF δQ Cn : ℝ) (hδ : δQ ≤ 1) (sm : 0 < 1/2 - 20*δF^2) (β : ℝ)
      (hc : ((2*actualOldNativeT0Radius432 step.L step.J+1 : ℕ):ℝ) ≤ Cn)
      (hJ : 0 < step.J) (hQ : 0 < δQ) {K : ℝ} (hk : 0 ≤ K)
      (hs : Cn ≤ K * ((2*actualOldNativeT0Radius432 step.L step.J+1:ℕ):ℝ))
      (ht : 0 < β*step.κ) (region : Finset (Plaquette M.val)) :
      Run 1 (n:=step.L*M.val) (m:=M.val)
        (BlockNoise.forward (actualOldNativeLiteralT0RawGeometry432
          (N:=Nat.toPNat (step.L*M.val) (Nat.mul_pos step.hL M.pos)) (M:=M)
          (step:=step) (hNM:=rfl) order z δF δQ Cn) hδ β step.κ)
        (previous (actualOldNativeT0Radius432 step.L step.J) step.hL region
          (2*actualOldNativeT0Radius432 step.L step.J+1+2*step.L))
        region (β*step.κ/192)
        (2*(JointBox.unitCost step.J K δQ * (((2*step.J+9:ℕ):ℝ)^4*6))^2)
        ((bonds region).card * (288/(β*step.κ)))
  | join {n m k d j : ℕ} [NeZero m] {P : Config n → Config m → ℝ}
      {Q : Config m → Config k → ℝ}
      {I : Finset (Plaquette n)} {O : Finset (Plaquette m)} {U : Finset (Plaquette k)}
      {H A B K C D : ℝ} :
      Run d P I O H A B → Run j Q O U K C D →
      Run (d+j) (BlockNoise.compose P Q) I U (min K (H/max 1 C)) (C*A) (D+C*B)

theorem estimate {d n m : ℕ} {P : Config n → Config m → ℝ}
    {I : Finset (Plaquette n)} {O : Finset (Plaquette m)}
    {H A B : ℝ} (x : Run d P I O H A B) [NeZero n] [NeZero m] : Estimate d P I O H A B := by
  rename_i hn hm
  revert hn hm
  induction x with
  | one step order z δF δQ Cn hδ sm β hc hJ hQ hk hs ht region =>
    intro _ _
    exact literal step order z δF δQ Cn hδ sm β hc hJ hQ hk hs ht region
  | join _ _ h k =>
    intro hn hm
    exact combine _ _ (@h hn inferInstance) (@k inferInstance hm)

end
end XuGap.RegionalLaw
#print axioms XuGap.RegionalLaw.Run
#print axioms XuGap.RegionalLaw.estimate
