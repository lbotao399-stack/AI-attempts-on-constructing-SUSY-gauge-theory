import ExactContacts.FiniteMean
import ExactContacts.TrialCost

/-!
# One-coordinate estimate for the damped absolute value
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

def damp (s : ℝ) (z : ℂ) : ℝ := Real.exp (-(s*‖z‖))

theorem damp_nonneg (s : ℝ) (z : ℂ) : 0 ≤ damp s z := (Real.exp_pos _).le

theorem damp_le {s : ℝ} (h : 0 ≤ s) (z : ℂ) : damp s z ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem damp_mono {s t : ℝ} (h : s ≤ t) (z : ℂ) : damp t z ≤ damp s z :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h (norm_nonneg _)))

variable {f : ℝ → ℂ} {D : ℝ → ℝ} {x s : ℝ}

def excess (d J : ℕ) : ℝ := (2*d:ℕ)/(J:ℝ)

theorem trial_avg [NeZero J] (p : 1 ≤ R) (j : Fin 4) (h : |x| ≤ 1) (w : 1 ≤ D x)
    (v : ∀ i : Fin J, 0 ≤ D (trial R j i) ∧ D (trial R j i) ≤ 7)
    (u : Section D d f) (y : 0 ≤ s) :
    avg (fun i : Fin J => damp (s * price d J R) (f (trial R j i))) ≤
      damp s (f x) + excess d J := by
  let P := fun i : Fin J => price d J R * ‖f (trial R j i)‖ < ‖f x‖
  let r := fun i : Fin J => if P i then (1:ℝ) else 0
  have e : avg r ≤ excess d J := by
    rw [avg,Fintype.card_fin,Finset.sum_boole]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (trial_few p j h w v u)) (by positivity)
  refine (avg_mono (g:=fun i => damp s (f x) + r i) ?_).trans ?_
  · intro i
    dsimp only [r]
    split
    · have z := zero_le_one.trans (price_one d (NeZero.pos J) p)
      exact (damp_le (mul_nonneg y z) _).trans (le_add_of_nonneg_left (damp_nonneg _ _))
    rename_i e
    rw [add_zero,damp,damp,Real.exp_le_exp,neg_le_neg_iff,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt e) y
  rw [avg_add,avg_const]
  exact add_le_add_left e _

end ExactContacts.Fluctuation
