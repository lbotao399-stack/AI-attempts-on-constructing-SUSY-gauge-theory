import Calibration.Three
import Calibration.Recover

/-! Two unrelated radii can share one scale. The minimum of the sum is attained even if the sum is constant. -/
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

def totalCurve (C : MultipletChart Z F) (K : TensorBasis V) (z : ℕ → Momentum)
    (t : ℝ) (i j : Test K) (n m : ℕ) : Curve :=
  plus (three C K z t i n) (three C K z t j m)

def loss (C : MultipletChart Z F) (K : TensorBasis V) (z : ℕ → Momentum)
    (t : ℝ) (i j : Test K) (n m : ℕ) : ℝ :=
  residual (totalCurve C K z t i j n m)

variable (ht : 0 ≤ t) (hn : clearance (z i.2.2.2) < (n:ℝ))
    (hm : clearance (z j.2.2.2) < (m:ℝ))
include P ht hn hm

theorem total_convex : convexData (totalCurve C K z t i j n m) :=
  plus_convex (three_convex P ht hn) (three_convex P ht hm)

theorem total_eq (r : ℝ) :
    quad (totalCurve C K z t i j n m) r =
      ‖heat J (t/2) (entry C r⁻¹ K z i n)‖^2 +
      ‖heat J (t/2) (entry C r⁻¹ K z j m)‖^2 := by
  rw [totalCurve,plus_eval,three_cost P ht hn,three_cost P ht hm]

theorem attains :
    ∃ r : ℝ, ‖heat J (t/2) (entry C r⁻¹ K z i n)‖^2 +
      ‖heat J (t/2) (entry C r⁻¹ K z j m)‖^2 = loss C K z t i j n m := by
  refine ⟨minimumScale (totalCurve C K z t i j n m),?_⟩
  rw [← total_eq P ht hn hm,optimal (total_convex P ht hn hm)]
  rfl

theorem loss_nonneg : 0 ≤ loss C K z t i j n m := by
  obtain ⟨r,hr⟩ := attains P ht hn hm
  rw [← hr]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem loss_le (κ : ℝ) :
    loss C K z t i j n m ≤ ‖heat J (t/2) (entry C κ K z i n)‖^2 +
      ‖heat J (t/2) (entry C κ K z j m)‖^2 := by
  have h := residual_le (total_convex P ht hn hm) κ⁻¹
  rw [total_eq P ht hn hm,inv_inv] at h
  exact h

theorem loss_zero {κ : ℝ} (h : weakNormalization C κ) :
    loss C K z t i j n m = 0 := by
  have hb := loss_le P ht hn hm κ
  rw [entry_exact P h i hn,entry_exact P h j hm,map_zero,norm_zero] at hb
  exact le_antisymm (by simpa using hb) (loss_nonneg P ht hn hm)

#print axioms XuGap.Calibration.totalCurve
#print axioms XuGap.Calibration.loss
#print axioms XuGap.Calibration.total_convex
#print axioms XuGap.Calibration.total_eq
#print axioms XuGap.Calibration.attains
#print axioms XuGap.Calibration.loss_nonneg
#print axioms XuGap.Calibration.loss_le
#print axioms XuGap.Calibration.loss_zero

end XuGap.Calibration
