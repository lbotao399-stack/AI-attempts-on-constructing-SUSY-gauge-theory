import Calibration.Least
import Calibration.Pairs

/-! The native heat cost at any scale is recovered from the three positive coefficients 1, 1/2 and 1/3. Use the exact moving-window identity after clearance. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) {K : TensorBasis V} {z : ℕ → Momentum}
variable {t : ℝ} {i j : Test K} {n m : ℕ}

def three (C : MultipletChart Z F) (K : TensorBasis V) (z : ℕ → Momentum)
    (t : ℝ) (i : Test K) (n : ℕ) : Curve :=
  interpolate (cost C 1 K z t i n) (cost C (2:ℝ)⁻¹ K z t i n)
    (cost C (3:ℝ)⁻¹ K z t i n)

def ideal (C : MultipletChart Z F) (K : TensorBasis V) (z : ℕ → Momentum)
    (t : ℝ) (i : Test K) (n : ℕ) : Curve :=
  normCurve (heat J (t/2)
    (observedColumn C K z 1 i n - observedColumn C K z 0 i n))
    (heat J (t/2) (observedColumn C K z 0 i n))

include P in
theorem exact_cost (ht : 0 ≤ t) (hn : clearance (z i.2.2.2) < (n:ℝ)) (r : ℝ) :
    cost C r⁻¹ K z t i n = quad (ideal C K z t i n) r := by
  rw [cost,square_eq J ht,entry,defect_eq (labels_parity P.label) _ _ _ hn,
    sample_affine,map_add,← Complex.coe_smul,map_smul,Complex.coe_smul,ideal,norm_eval]
  rfl

include P in
theorem three_eq (ht : 0 ≤ t) (hn : clearance (z i.2.2.2) < (n:ℝ)) :
    three C K z t i n = ideal C K z t i n := by
  have h := exact_cost P ht hn 1
  rw [inv_one] at h
  rw [three,h,exact_cost P ht hn 2,exact_cost P ht hn 3,recover_curve]

include P in
theorem three_convex (ht : 0 ≤ t) (hn : clearance (z i.2.2.2) < (n:ℝ)) :
    convexData (three C K z t i n) := by
  rw [three_eq P ht hn,ideal]
  exact norm_convex _ _

include P in
theorem three_cost (ht : 0 ≤ t) (hn : clearance (z i.2.2.2) < (n:ℝ)) (r : ℝ) :
    quad (three C K z t i n) r = ‖heat J (t/2) (entry C r⁻¹ K z i n)‖^2 := by
  rw [three_eq P ht hn,← exact_cost P ht hn r,cost,square_eq J ht]

#print axioms XuGap.Calibration.three
#print axioms XuGap.Calibration.ideal
#print axioms XuGap.Calibration.exact_cost
#print axioms XuGap.Calibration.three_eq
#print axioms XuGap.Calibration.three_convex
#print axioms XuGap.Calibration.three_cost

end XuGap.Calibration
