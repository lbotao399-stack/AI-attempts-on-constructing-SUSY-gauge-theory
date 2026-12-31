import TreeSlice.Budget

/-! Reserve one additional unit of slack times the coupling. This also covers a completely flat patch or a vanishing initial speed. -/
namespace XuGap.TreeSlice
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open PatchGap (word letters letter gauge transport)
open AxialCopies (distance distance_one triangle left_iso right_iso)
open Filter Topology
open scoped Matrix.Norms.Operator
variable {n : ℕ} [NeZero n] {x y : Site n} {p q : List Step}
    {g : Site n → SU2} {U : Config n} {δ : ℝ}

open PatchGap (Fan Predictor Bond loss minimal price closeOn)
open AxialCopies (conversion conversion_nn weak_chord)
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {f : Fan n S J} {z : Predictor n S T J K I} {F C : ℕ} {d u : ℝ}

open AxialCopies (meanCost meanCost_nn)
variable {s : Finset (Bond S T I)} {b : Bond S T I} {W t : ℝ}

def band (F C : ℕ) (s : Finset (Bond S T I)) (W d u : ℝ) :=
  min 1 (min d u) / (1 + budget F C s * (W+1))

theorem positive (hw : 0 ≤ W) (hd : 0 < d) (hu : 0 < u) : 0 < band F C s W d u :=
  div_pos (lt_min zero_lt_one (lt_min hd hu))
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg budget_nn (by positivity)))

theorem room (hw : 0 ≤ W) (ht : 0 < t) (h : t ≤ band F C s W d u) :
    budget F C s * ((W+1)*t) < min 1 (min d u) := by
  rw [band,le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg budget_nn (by positivity)))] at h
  linarith

theorem safe {V : Config n} (hw : 0 ≤ W) (ht : 0 < t) (h : t ≤ band F C s W d u)
    (k : z.b ∈ s) (len : z.Length F C) (a : closeOn (gauge g V) z.links (W*t)) :
    Safe z V g F C ((W+1)*t) d u := by
  obtain ⟨i,j⟩ := lt_min_iff.mp (room hw ht h)
  obtain ⟨l,r⟩ := lt_min_iff.mp j
  have nn : 0 ≤ (W+1)*t := by positivity
  have fit := (mul_le_mul_of_nonneg_right ((AxialCopies.ceiling_price k).trans base) nn).trans_lt i
  rw [div_mul_eq_mul_div,div_lt_iff₀ (z.b.estimate _).pos,one_mul] at fit
  refine ⟨⟨len,fun e he => (a e he).trans (by linarith),nn,
    (mul_le_mul_of_nonneg_right (AxialCopies.ceiling_flip.trans base) nn).trans i.le,fit⟩,?_,?_⟩
  · simpa only [axialCost,mul_assoc] using (mul_le_mul_of_nonneg_right pair_le nn).trans_lt l
  exact (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (displacement_nn _ _ _)).trans (share k)) nn).trans_lt r

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.band
#print axioms XuGap.TreeSlice.positive
#print axioms XuGap.TreeSlice.room
#print axioms XuGap.TreeSlice.safe
