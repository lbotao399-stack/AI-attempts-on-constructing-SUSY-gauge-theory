import TreeSlice.Tag

/-! At fixed length ceilings take a common bound over the template family. There is no sum over the placement or over copies of any template. -/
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

def axialCost (F : ℕ) := 3*((F:ℝ)*conversion)

theorem axial_nn (F : ℕ) : 0 ≤ axialCost F :=
  mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) conversion_nn)

def displacement (F C : ℕ) (b : Bond S T I) := meanCost b (max F C)*price (max F C)

theorem displacement_nn (F C : ℕ) (b : Bond S T I) : 0 ≤ displacement F C b :=
  mul_nonneg (meanCost_nn _ _) (PatchGap.price_nn _)

def budget (F C : ℕ) (s : Finset (Bond S T I)) := AxialCopies.ceiling F C s + axialCost F +
  ∑ b ∈ s, (limit b F C + displacement F C b)

theorem head : AxialCopies.ceiling F C s + axialCost F ≤ budget F C s :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun b _ =>
    add_nonneg (limit_nn b _ _) (displacement_nn _ _ b))

theorem base : AxialCopies.ceiling F C s ≤ budget F C s :=
  (le_add_of_nonneg_right (axial_nn F)).trans head

theorem budget_nn : 0 ≤ budget F C s := AxialCopies.ceiling_nn.trans base

theorem pair_le : axialCost F ≤ budget F C s :=
  (le_add_of_nonneg_left AxialCopies.ceiling_nn).trans head

theorem share (h : b ∈ s) : limit b F C + displacement F C b ≤ budget F C s :=
  (Finset.single_le_sum (f := fun a => limit a F C + displacement F C a)
    (fun a _ => add_nonneg (limit_nn a F C) (displacement_nn F C a)) h).trans
    (le_add_of_nonneg_left (add_nonneg AxialCopies.ceiling_nn (axial_nn _)))

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.axialCost
#print axioms XuGap.TreeSlice.axial_nn
#print axioms XuGap.TreeSlice.displacement
#print axioms XuGap.TreeSlice.displacement_nn
#print axioms XuGap.TreeSlice.budget
#print axioms XuGap.TreeSlice.head
#print axioms XuGap.TreeSlice.base
#print axioms XuGap.TreeSlice.budget_nn
#print axioms XuGap.TreeSlice.pair_le
#print axioms XuGap.TreeSlice.share
