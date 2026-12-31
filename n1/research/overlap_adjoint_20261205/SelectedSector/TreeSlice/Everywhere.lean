import TreeSlice.Band

/-! Outside the weak region use the exact diameter two. The constant can depend on the fixed block data and thresholds, as allowed in the local tree-slice comparison. -/
namespace XuGap.TreeSlice
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open PatchGap (word letters letter gauge transport)
open AxialCopies (distance distance_one triangle left_iso right_iso)
open Filter Topology
variable {n : ℕ} [NeZero n] {x y : Site n} {p q : List Step}
    {g : Site n → SU2} {U : Config n} {δ : ℝ}

open PatchGap (Fan Predictor Bond loss minimal price closeOn)
open AxialCopies (conversion conversion_nn weak_chord)
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {f : Fan n S J} {z : Predictor n S T J K I} {F C : ℕ} {d u : ℝ}

open AxialCopies (meanCost meanCost_nn)
variable {s : Finset (Bond S T I)} {b : Bond S T I} {W t : ℝ}

section
open scoped Matrix.Norms.L2Operator
open ActualNativeAdjointPathLipschitz851 ActualNativeAdditiveAxialCurl851

theorem diameter (v : SU2) : chord v ≤ 2 := by
  rw [← distance_one,AxialCopies.distance,fund_one]
  exact (norm_sub_le (fundamental v) (1:Mat2)).trans (by rw [fund_norm_one,norm_one]; norm_num)

end

open scoped Matrix.Norms.Operator

def cost (F C : ℕ) (s : Finset (Bond S T I)) (W d u : ℝ) :=
  max (budget F C s*(W+1)) (2/band F C s W d u)

theorem cost_nn (hw : 0 ≤ W) : 0 ≤ cost F C s W d u :=
  (mul_nonneg budget_nn (show 0 ≤ W+1 by positivity)).trans (le_max_left _ _)

variable {v : SU2}

theorem any_positive (hw : 0 ≤ W) (hd : 0 < d) (hu : 0 < u) (ht : 0 < t)
    (k : z.b ∈ s) (len : z.Length F C) (a : closeOn (gauge g U) z.links (W*t))
    (h : obeys z U d u v) :
    chord (transport (g z.start) (g z.finish) v) ≤ cost F C s W d u*t := by
  by_cases r : t ≤ band F C s W d u
  · have w := safe hw ht r k len a
    rw [unique w h]
    refine (AxialCopies.predictor_chord w.weak).trans ?_
    have l : displacement F C z.b ≤ budget F C s :=
      (le_add_of_nonneg_left (limit_nn _ _ _)).trans (share k)
    have m := (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ W+1)).trans
      (le_max_left _ (2/band F C s W d u))
    simpa only [cost,displacement,mul_assoc] using mul_le_mul_of_nonneg_right m ht.le
  refine (diameter _).trans ?_
  have q := positive (F := F) (C := C) (s := s) hw hd hu
  calc
    _ = 2/band F C s W d u * band F C s W d u := (div_mul_cancel₀ _ q.ne').symm
    _ ≤ _ := mul_le_mul (le_max_right _ _) (le_of_not_ge r) q.le (cost_nn hw)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.diameter
#print axioms XuGap.TreeSlice.cost
#print axioms XuGap.TreeSlice.cost_nn
#print axioms XuGap.TreeSlice.any_positive
