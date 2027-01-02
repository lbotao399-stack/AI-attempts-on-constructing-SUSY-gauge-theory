import ExactContacts.FramedStripe
import ExactContacts.SmallWitness

/-!
# The crossed ordered contact has a uniform two-point oscillation in every frame
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

theorem stripe_gap (hn : 4 ≤ n) (he : Even n) (ha : 0 < a)
    (x : Site n) (P : Raw) (z : ℂ) (u : SU2) :
    defect a x P z (alternating n u) - defect a x P z (alternating n 1) =
      ((a ^ (-7 : ℝ) * (4 - traceReal (fundamental u) ^ 2) / 4 : ℝ) : ℂ) := by
  have e : traceReal (fundamental 1) = 2 := by
    change traceReal (1 : Mat2) = 2
    norm_num [traceReal, Matrix.trace, Fin.sum_univ_two]
  simp only [defect,map_sub,scalar_stripe he,stripe_test hn he ha,e,
    sub_sub_sub_cancel_right,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  norm_num
  ring

theorem defect_visible (hn : 4 ≤ n) (he : Even n) (ha : 0 < a) (b : 1 ≤ R)
    (x : Site n) (P : Raw) (z : ℂ) :
    Visible R (a ^ (-7 : ℝ) / (8 * R^2)) (defect a x P z) := by
  intro f
  obtain ⟨u,h,p⟩ := scaled_link b
  have i : 0 < R := zero_lt_one.trans_le b
  have m (v : SU2) (k : ‖(1:Mat2)-fundamental v‖ ≤ 2/R) (l : Link n) :
      ‖(1:Mat2)-fundamental (alternating n v l)‖ ≤ 2/R := by
    rw [alternating]
    split
    · exact k
    rw [show fundamental 1 = 1 from rfl, sub_self, norm_zero]
    positivity
  have t := norm_sub_le (defect a x P z (alternating n u)) (defect a x P z (alternating n 1))
  rw [stripe_gap hn he ha,Complex.norm_real,Real.norm_eq_abs] at t
  have q := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left p (Real.rpow_nonneg ha.le (-7))) (by norm_num : (0:ℝ) ≤ 4)).trans
      ((le_abs_self _).trans t)
  rw [show a ^ (-7:ℝ) * (1/R^2)/4 = 2*(a ^ (-7:ℝ)/(8*R^2)) by ring] at q
  by_cases y : a ^ (-7:ℝ)/(8*R^2) ≤ ‖defect a x P z (alternating n u)‖
  · exact ⟨alternating n u,m u h,by rwa [framed_defect hn he ha]⟩
  refine ⟨alternating n 1,m 1 ?_,?_⟩
  · rw [show fundamental 1 = 1 from rfl,sub_self,norm_zero]
    positivity
  rw [framed_defect hn he ha]
  linarith only [q,y]

end ExactContacts.Fluctuation
