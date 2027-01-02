import Su2Network.Average

/-! The relative lifted increment has a summable series on the same admissible chart as the determinant identity. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def projectionCost (s : ℝ) :=
  avgFee s (treeCost s) * (1 + avgFee s 3) + avgFee s 3 * avgFee s (treeCost s)

def liftCost (s M : ℝ) := diracCost s M + projectionCost s
def relativeCost (s M : ℝ) := 20000 * slotCost s * liftCost s M

theorem projectionCost_pos (s : ℝ) : 0 < projectionCost s := by
  have ha := avgFee_pos s (treeCost_pos s)
  have hb := avgFee_pos s (show (0:ℝ) < 3 by norm_num)
  unfold projectionCost
  positivity

theorem relativeCost_pos {s M : ℝ} (hs : 0 < s) (hm : 0 ≤ M) : 0 < relativeCost s M :=
  mul_pos (mul_pos (by norm_num) (cost_pos hs)) (add_pos (diracCost_pos hs hm) (projectionCost_pos s))

structure Room (d : Window) (M : ℝ) : Prop extends Small d M where
  cell : cellCost d.rate * d.radius ≤ 1
  mean : avgFee d.rate (treeCost d.rate) * d.radius ≤ 1
  logs : relativeCost d.rate M * d.radius ≤ 1/2

variable [NeZero n] {d : Window} {β m M : ℝ} {U : Config (n*3)}

theorem projection_rows (U : Config (n*3)) (hd : Room d M) :
    FineRows d (fun u => (avg (move U u))ᵀ * avg (move U u) -
      (avg (actual U))ᵀ * avg (actual U)) (projectionCost d.rate * d.radius) := by
  obtain ⟨ha,hb⟩ := average_base d U
  obtain ⟨hf,hg⟩ := average_delta U hd.link hd.cell
  apply (change_product hb ha hg hf).mono
  have he := mul_le_mul_of_nonneg_left hd.mean
    (mul_nonneg (avgFee_pos d.rate (treeCost_pos d.rate)).le d.radius_pos.le)
  unfold projectionCost
  linarith

theorem lift_rows (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M) :
    FineRows d (fun u => full m (move U u) - lifted U m) (liftCost d.rate M * d.radius) := by
  rw [liftCost,add_mul]
  apply ((dirac_rows h hm hM hd.toSmall).add (projection_rows U hd)).congr
  intro u _
  rw [← full_actual,full,full,wilson_actual,actual_dirac,add_sub_add_comm]

theorem relative_rows (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M) :
    FineRows d (fun u => relative U m (move U u)) (relativeCost d.rate M * d.radius) := by
  have hh := (base_inverse h hm hM hd.tilt).mul ((lift_rows h hm hM hd).scale (-1))
  rw [norm_neg,norm_one,one_mul] at hh
  rw [relativeCost,mul_assoc _ (liftCost _ _)]
  apply hh.congr
  intro u _
  rw [neg_one_smul,neg_sub]
  rfl

omit [NeZero n] in
theorem in_ball (U : Config n) (hd : Room d M) (hM : 0 ≤ M) {u : Chart n}
    (hu : Inside d.radius u) : ‖move U u - actual U‖ ≤ width M :=
  (move_close U u hu (by linarith [hd.chart,width_small hM])).trans hd.chart

end XuGap.Su2Construction.Network
end
