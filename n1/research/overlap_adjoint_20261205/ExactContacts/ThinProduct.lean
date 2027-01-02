import ExactContacts.PatchProduct

/-!
# The threshold for a small geometric mean at fixed cutoff
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature
variable {r L : ℝ}

def thin (P : Bool) (F : Site n → Config n → ℂ) (r L : ℝ) :=
  {U : Config n | productAt F r (periodic P U) ≤ (r * Real.exp (-L))^(n^4)}

theorem thin_meas (P : Bool) {F : Site n → Config n → ℂ}
    (a : ∀ x, Continuous (F x)) (r L : ℝ) : MeasurableSet (thin P F r L) :=
  measurableSet_le ((productAt_cont a r).comp (periodic_cont P)).measurable measurable_const

theorem product_loss (F : Site n → Config n → ℂ) (p : 0 < r) (L : ℝ)
    (U : Config n) (h : productAt F r U ≤ (r * Real.exp (-L))^(n^4)) :
    ((n^4:ℕ):ℝ) * L ≤ losses F r (r/Real.exp (((n^4:ℕ):ℝ)*L)) U := by
  let η := r / Real.exp (((n^4:ℕ):ℝ)*L)
  have t : 0 < η := by unfold η; positivity
  by_cases v : ∀ x, η ≤ ‖F x ((shift x).cfg U)‖
  · have b := (full_reading (r:=r) F t U v).symm.le.trans
      (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
    rw [mul_pow,←Real.exp_nat_mul,mul_left_comm,←Real.exp_add] at b
    have d := Real.one_le_exp_iff.mp ((le_mul_iff_one_le_right
      (by positivity : 0 < r^(n^4))).mp b)
    rw [mul_neg,←sub_eq_add_neg,sub_nonneg] at d
    exact d
  push_neg at v
  obtain ⟨i,v⟩ := v
  have b := hit_floor F p t U i v.le
  rw [show r/η = Real.exp (((n^4:ℕ):ℝ)*L) by unfold η;field_simp,Real.log_exp] at b
  exact b

end ExactContacts.Fluctuation
