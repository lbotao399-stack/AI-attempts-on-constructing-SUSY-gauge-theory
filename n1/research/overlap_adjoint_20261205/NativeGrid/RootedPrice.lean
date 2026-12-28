import RootedTerm

/-!
# Pass the connected length bound to the native distance and the winding tail
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 (Mat)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance fundamental colorBasis)
open XuGap.ActualMagneticSignedPaths (Step)
variable {n : ℕ} [NeZero n]
open XuGap.ActualNativeStationaryRows
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeTorusWeight (torusNatDist torusShift torusNatDist_le indexNatLength torusWeight)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate nativeRate_nonneg)
variable {s : Selection} {A : Config n} {a C : ℝ}

def rootRate (a : ℝ) := min (a/8) nativeRate

theorem rootRate_pos (ha : 0 < a) : 0 < rootRate a := by
  apply lt_min (by positivity)
  rw [nativeRate]
  exact div_pos XuGap.ActualNativeGlobalBand.globalWidth_pos (by norm_num)

theorem rooted_weight (ha : 0 < a) (i j : FullIndex n) (t : RootedTerm n)
    (e : joins i j t) :
    stationaryWeight n (rootRate a) i j * Real.exp (a/2*t.radius) ≤
      (1+(t.radius:ℝ)) * Real.exp (a*t.radius) := by
  have r := mul_le_mul_of_nonneg_right (min_le_left (a/8) nativeRate)
    (Nat.cast_nonneg (α:=ℝ) (torusNatDist n i.1 j.1))
  have q := mul_le_mul_of_nonneg_left (joins_le _ _ _ e) (show 0 ≤ a/8 by positivity)
  apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le
    (show 1 ≤ 1+(t.radius:ℝ) by simp))
  rw [stationaryWeight,torusWeight,←Real.exp_add,Real.exp_le_exp,rootRate]
  linarith only [r,q]

theorem rooted_entry (ha : 0 < a) (A : Config n) (i j : FullIndex n)
    (t : RootedTerm n) (e : joins i j t) :
    stationaryWeight n (rootRate a) i j *
      (‖(t.eval A).coef‖ * Real.exp (a/2*(t.eval A).radius)) ≤ t.cost a := by
  rw [mul_left_comm,RootedTerm.cost]
  exact mul_le_mul (coefficient_norm _ _ _) (rooted_weight ha i j t e)
    (by unfold stationaryWeight torusWeight; positivity) (norm_nonneg _)

theorem rooted_sum {α : Type} (ha : 0 < a) (A : Config n) (i j : FullIndex n)
    (R : Finset α) (t : α → RootedTerm n) (e : ∀ l ∈ R, joins i j (t l)) :
    stationaryWeight n (rootRate a) i j * ∑ l ∈ R,
      ‖((t l).eval A).coef‖ * Real.exp (a/2*((t l).eval A).radius) ≤
        ∑ l ∈ R, (t l).cost a := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun l h => rooted_entry ha A i j (t l) (e l h))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.rootRate_pos
#print axioms XuGap.MagneticGrid.rooted_weight
#print axioms XuGap.MagneticGrid.rooted_entry
#print axioms XuGap.MagneticGrid.rooted_sum
