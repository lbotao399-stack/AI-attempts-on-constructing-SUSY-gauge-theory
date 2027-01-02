import ExactContacts.FaceTail

/-!
# One plaquette costs three inverse powers under normalized Haar
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}

theorem face_unit (R : ℝ) : faceAverage R ≤ 1 := by
  refine (integral_mono (gaussian_finite R) (integrable_const (1:ℝ))
    (gaussian_unit R)).trans ?_
  simp

theorem face_nonnegative (R : ℝ) : 0 ≤ faceAverage R :=
  integral_nonneg fun _ => (gaussian_pos _ _).le

theorem face_scale (p : 0 < R) :
    faceAverage R ≤ 65536*R⁻¹^3 := by
  obtain ⟨k,l⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ)<2)
  induction k generalizing R with
  | zero =>
    rw [pow_zero] at l
    have b : 1 ≤ R⁻¹ := one_le_inv₀ p |>.mpr l.le
    exact (face_unit _).trans (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ b))
  | succ k ih =>
    rw [pow_succ] at l
    have t := ih (R:=R/2) (by positivity) ((div_lt_iff₀ (by norm_num)).mpr l)
    refine (face_recurrence p).trans ((add_le_add
      (link_upper (by positivity : 0 < 4/R)) (mul_le_mul_of_nonneg_left t
        (by norm_num : (0:ℝ) ≤ 1/16))).trans ?_)
    rw [inv_div,div_eq_mul_inv,div_eq_mul_inv]
    exact le_of_eq (by ring)

theorem face_envelope (z : R^2 = β+1) (u : SU2) :
    plaquetteWeight β (fundamental u) ≤ (Real.exp β * Real.exp 2) * gaussian R u := by
  have d : ‖1-fundamental u‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,fund_norm_one]; norm_num
  have t := pow_le_pow_left₀ (norm_nonneg _) d 2
  unfold plaquetteWeight gaussian
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (LinkVolume.collar_upper _)).trans ?_
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp,mul_pow,z,fundamental_chord_sq]
  rw [fundamental_chord_sq] at t
  nlinarith

theorem face_plain (p : 0 ≤ β) (u : SU2) :
    plaquetteWeight β (fundamental u) ≤ Real.exp β * Real.exp 2 :=
  (LinkVolume.face_upper p _).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by norm_num)))

end ExactContacts.Radial
