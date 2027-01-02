import BlockNoise.Request

/-! A nonempty finite chain consists exclusively of the numerical raw predictor kernels above. The side lengths, finite alphabets, thresholds and couplings can change at each step. Every interior measure is the original product Haar measure. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory

open ActualOldReverseRawTaggedPredictor432

inductive Chain : ℕ → {n m : ℕ} → (Config n → Config m → ℝ) → Prop where
  | one {n m : ℕ} [NeZero n] [NeZero m]
      {Patch Order TagA TagB Box Edge Face : Type} {JN : ℕ}
      [Fintype Patch] [Fintype Order] [Fintype TagB] [Fintype Box]
      [Fintype TagA] [Fintype Edge] [Fintype Face]
      [Nonempty Order] [Nonempty TagA] [Nonempty TagB] [Nonempty Box]
      (G : RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
        (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
      (hδ : G.δQ ≤ 1) (β κ : ℝ)
      (cover : ∀ (U : Config n) (y : Site m), ¬rawSiteOK432 G U y →
        ∃ t, rawSiteEligible432 G U y t)
      (h : 0 ≤ β*κ) (R : NativeTags.Paired G) : Chain 1 (forward G hδ β κ)
  | join {n m k i j : ℕ} {P : Config n → Config m → ℝ} {Q : Config m → Config k → ℝ} :
      Chain i P → Chain j Q → Chain (i+j) (compose P Q)

theorem chain {n m d : ℕ} {P : Config n → Config m → ℝ} (x : Chain d P) : Transition P := by
  induction x with
  | one G hδ β κ c h R => exact raw G hδ β κ c h R
  | join _ _ a b => exact next _ _ a b

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.Chain
#print axioms XuGap.BlockNoise.chain
