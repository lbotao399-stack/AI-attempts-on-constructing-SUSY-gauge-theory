import ExactContacts.BulkLog

/-!
# Detecting a small product without ignoring exact zeros of any factor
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
variable {r η L : ℝ}

def productAt (F : Site n → Config n → ℂ) (r : ℝ) (U : Config n) :=
  ∏ x, min r ‖F x ((shift x).cfg U)‖

theorem productAt_cont {F : Site n → Config n → ℂ} (a : ∀ x, Continuous (F x)) (r : ℝ) :
    Continuous (productAt F r) := by
  apply continuous_finset_prod
  intro x _
  exact continuous_const.min (((a x).comp (show Continuous (shift x).cfg from
    continuous_pi fun _ => continuous_apply _)).norm)

theorem short_factor {r : ℝ} (v : 0 < η) {z : ℂ} (k : η ≤ ‖z‖) :
    Real.exp (shortfall r η z) * min r ‖z‖ = r := by
  rw [shortfall,Real.exp_log (zero_lt_one.trans_le (le_max_left _ _)),max_eq_right k]
  have h := v.trans_le k
  rcases le_total r ‖z‖ with a|a
  · rw [min_eq_left a,max_eq_left ((div_le_one h).mpr a),one_mul]
  rw [min_eq_right a,max_eq_right ((one_le_div h).mpr a),div_mul_cancel₀ _ h.ne']

theorem full_reading (F : Site n → Config n → ℂ) (v : 0 < η)
    (U : Config n) (b : ∀ x, η ≤ ‖F x ((shift x).cfg U)‖) :
    Real.exp (losses F r η U) * productAt F r U = r^(n^4) := by
  rw [losses,productAt,Real.exp_sum,←Finset.prod_mul_distrib]
  simp only [short_factor (r:=r) v (b _),Finset.prod_const,Finset.card_univ,
    show Fintype.card (Site n) = n^4 by simp [Site];ring]

theorem hit_floor (F : Site n → Config n → ℂ) (p : 0 < r) (v : 0 < η)
    (U : Config n) (i : Site n) (b : ‖F i ((shift i).cfg U)‖ ≤ η) :
    Real.log (r/η) ≤ losses F r η U := by
  refine le_trans ?_ (Finset.single_le_sum (f:=fun x => shortfall r η (F x ((shift x).cfg U)))
    (fun _ _ => shortfall_nonneg _ _ _) (Finset.mem_univ i))
  dsimp only
  rw [shortfall,max_eq_left b]
  exact Real.log_le_log (by positivity) (le_max_right _ _)

end ExactContacts.Fluctuation
