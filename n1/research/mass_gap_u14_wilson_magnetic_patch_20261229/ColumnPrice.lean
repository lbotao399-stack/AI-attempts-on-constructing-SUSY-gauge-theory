import WilsonPatch.GaugeLaw
import BareLaw

/-!
# Price of a bounded measured column in the magnetic action
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable (b : Micro S)


theorem integral_upper (c : CollarConstant) (z : Column b) :
    z.integral ≤ baseline b.β b.side * polarGain b.β b.side * z.scale := by
  have p := (z.bound 1).1.trans (z.bound 1).2
  apply magnetic_price c b.nonneg (density_integrable z) p
  intro A
  exact mul_le_mul_of_nonneg_left (z.bound A).2 (gauge_positive _ _)

theorem quotient_interval {X Y d m P B : ℝ}
    (p : 0 < P) (b : 0 < B) (u : 0 < d) (v : 0 < m) (t : ℝ)
    (low : B * d ≤ X) (high : X ≤ B*P) (a : B * m ≤ Y) (z : Y ≤ B*P*t) :
    m/P ≤ Y/X ∧ Y/X ≤ P*t/d := by
  have x := (mul_pos b u).trans_le low
  have y := (mul_pos b v).trans_le a
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_left y.le x high)
    refine le_trans ?_ (div_le_div_of_nonneg_right a (mul_pos b p).le)
    exact (mul_div_mul_left m P b.ne').symm.le
  · refine (div_le_div_of_nonneg_left y.le (mul_pos b u) low).trans ?_
    refine (div_le_div_of_nonneg_right z (mul_pos b u).le).trans_eq ?_
    rw [mul_assoc,mul_div_mul_left _ _ b.ne']

#print axioms XuGap.MagneticGrid.WilsonPatch.integral_upper
#print axioms XuGap.MagneticGrid.WilsonPatch.quotient_interval

end XuGap.MagneticGrid.WilsonPatch
