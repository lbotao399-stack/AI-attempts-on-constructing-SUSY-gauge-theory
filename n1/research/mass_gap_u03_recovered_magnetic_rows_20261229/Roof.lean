import Recovered.Volume
import TwistSeries

/-! A vacuum bound at every truncation with no loss in the number of sites. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open scoped InnerProductSpace
open Finset Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op)
open XuGap.ActualMagneticGraphBound
open XuGap.MagneticFock947
variable {n m : ℕ} [NeZero n] {U : Config n} {B D : ℝ} {d : Band U B}
variable {Z : Reading d m}
def roof (B : ℝ) := (3/2:ℝ)*Real.exp (3*B^2/4)

theorem roof_pos (B : ℝ) : 0 < roof B := by unfold roof; positivity

theorem vacuum_roof (r : FlatControl d D) (o : Ordered Z)
    {P : WordSum n} (b : wordCost (vacuumRadius d D) P ≤ 1/4) (l : ℕ) :
    ‖vacuumPart Z P l‖ ≤ roof B := by
  have a := (vacuum_sum r o (extraSeries P l)).trans
    (mul_le_mul_of_nonneg_left (extra_cost (vacuumRadius_pos r) P
      (b.trans (by norm_num)) l) (determinant_nonnegative o))
  have p := uniform_det o (flat_ordered r.floor o).1.le
  have q := mul_le_mul_of_nonneg_left b (determinant_nonnegative o)
  rw [vacuum_split r o]
  apply (norm_add_le _ _).trans
  unfold roof
  linarith only [p,q,a,Complex.re_le_norm Z.D.det]

#print axioms XuGap.MagneticGrid.Recovered.roof
#print axioms XuGap.MagneticGrid.Recovered.roof_pos
#print axioms XuGap.MagneticGrid.Recovered.vacuum_roof

end XuGap.MagneticGrid.Recovered
end
