import TreeSlice.Frames

/-! Use the identity competitor in the weak gauge, then move it back to the original root frames. This bounds the actual minimum for every allowed choice of paired minimizers. -/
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

def scalarCost := PatchGap.size (E := Mat2) (F := ℝ) PatchGap.scalar

theorem scalar_nn : 0 ≤ scalarCost := by
  have t {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
      [NormedSpace ℝ Y] (L : X →L[ℝ] Y) : 0 ≤ PatchGap.size L := norm_nonneg L
  exact t (X := Mat2) (Y := ℝ) _

theorem scalar_loss (M : Mat2) : loss M 1 ≤ scalarCost*‖M-1‖ := by
  rw [loss,fund_one,star_one,mul_one]
  refine (le_abs_self _).trans ?_
  rw [abs_sub_comm,← Real.norm_eq_abs,← PatchGap.scalar_one,← map_sub]
  exact PatchGap.bounded (E := Mat2) (F := ℝ) PatchGap.scalar _

theorem compete (w : z.WeakPatch U g F C δ)
    {a : S → SU2} {b : T → SU2} (ha : a z.b.r = 1) (hb : b z.b.s = 1)
    (ma : minimal (z.l.inputs U) a) (mb : minimal (z.r.inputs U) b) :
    loss (z.matrix U a b) (transport (g z.start)⁻¹ (g z.finish)⁻¹ 1) ≤
      scalarCost*((AxialCopies.mean_bound z.b (max F C)).choose * (price (max F C)*δ)) := by
  have h := (z.ready U g w).self_of_nhds
  have l := (h.2.1 (z.l.paired _)).2.2 _ (z.l.rooted g _ ha) (z.l.minimum g U _ ma)
  have r := (h.2.2 (z.r.paired _)).2.2 _ (z.r.rooted g _ hb) (z.r.minimum g U _ mb)
  rw [← PatchGap.loss_move (g z.start) (g z.finish),PatchGap.transport_back,
    ← z.matrix_gauge U g,l,r]
  erw [← z.mean_eq]
  exact (scalar_loss _).trans (mul_le_mul_of_nonneg_left (mean_control w) scalar_nn)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.scalarCost
#print axioms XuGap.TreeSlice.scalar_nn
#print axioms XuGap.TreeSlice.scalar_loss
#print axioms XuGap.TreeSlice.compete
