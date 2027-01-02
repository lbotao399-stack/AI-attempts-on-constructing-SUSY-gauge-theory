import FrameComparison.Site

/-! For the raw predictor, the mean costs at most twice the mean chord. On failure compare its exact minimum test with the trial rotation and use the diameter for any sampled outcome. -/
namespace XuGap.FrameComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualNativeCurvatureChord851 (chord)
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualRepairPathCompatibility851 (chordInv chordConj)
open AxialCopies (distance relative left_iso right_iso distance_one)
open scoped InnerProductSpace
open ActualOldReverseRawTaggedPredictor432
open ActualNativeSignedPathStokes948 (signedTransport)
open ActualNativeSignedRootedPredictor851
variable {n m : ℕ} [NeZero n]
variable {Patch Order TagA TagB Box Edge Face : Type} {JN : ℕ}
variable (G : RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable [Fintype Patch] [Fintype Order]
variable (U : Config n) (a : Site m → TagA)
variable [NeZero m] [Fintype TagB] [Fintype Box] [Nonempty Box]
    (b : Link m → TagB) (hδ : G.δQ ≤ 1)

def mismatch (e : Link m) (r : SU2) :=
  ∑ t, rawBondWeight432 G e t * distance (rawConnector432 G U a e t) r

theorem good (e : Link m) (r : SU2) (he : rawBondOK432 G U a e) :
    distance (rawPredictor432 G U a b hδ e) r ≤ 2 * mismatch G U a e r := by
  classical
  simp only [rawPredictor432,rawSelectedBond432,dif_pos he]
  apply chosen (rawConnector432 G U a e) (rawBondWeight432 G e)
    (rawBondWeightNonneg432 G e) (rawBondWeightUnit432 G e)
  intro q
  exact (actualUniqueMean _ _ (rawBondWeightUnit432 G e) (rawBondOKNonzero432 G U a e hδ he) q).1

include hδ in
theorem failed (e : Link m) (r : SU2) (he : ¬ rawBondOK432 G U a e) :
    G.δQ ≤ mismatch G U a e r := by
  refine le_trans (le_of_not_gt ?_)
    (competitor (rawConnector432 G U a e) (rawBondWeight432 G e)
      (rawBondWeightNonneg432 G e) r)
  intro h
  exact he ((rawBondOKActualCost432 G U a e hδ).mpr ⟨r,h⟩)

theorem bond (e : Link m) (r : SU2) :
    G.δQ * distance (rawPredictor432 G U a b hδ e) r ≤ 2 * mismatch G U a e r := by
  have pos : 0 ≤ distance (rawPredictor432 G U a b hδ e) r := by
    rw [← relative]
    exact Real.sqrt_nonneg _
  by_cases he : rawBondOK432 G U a e
  · exact (mul_le_of_le_one_left pos hδ).trans (good G U a b hδ e r he)
  have d : distance (rawPredictor432 G U a b hδ e) r ≤ 2 := by
    rw [← relative]
    exact diameter _
  have n : 0 ≤ mismatch G U a e r := by
    refine Finset.sum_nonneg fun t _ => mul_nonneg (rawBondWeightNonneg432 G e t) ?_
    rw [← relative]
    exact Real.sqrt_nonneg _
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (failed G U a hδ e r he) pos).trans
    (mul_le_mul_of_nonneg_right d n)

end
end XuGap.FrameComparison
#print axioms XuGap.FrameComparison.mismatch
#print axioms XuGap.FrameComparison.good
#print axioms XuGap.FrameComparison.failed
#print axioms XuGap.FrameComparison.bond
