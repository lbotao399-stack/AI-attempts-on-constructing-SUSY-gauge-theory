import MarkedProduct.CommonCut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A bounded oscillation invalidates the replacement of the common-cut limit by one sequence of cutoffs. Here L is exp 1. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

def oscillation (_ : ℕ) (d : ℝ) :=
  Real.log (1/d) - Real.cos (Real.pi * Real.log (1/d)) / 2

theorem within_half (j : ℕ) (d : ℝ) :
    |oscillation j d - 1 * Real.log (1/d)| ≤ 1/2 := by
  unfold oscillation
  rw [one_mul,sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by norm_num)

def delta (b : ℝ) (n : ℕ) : ℝ := Real.exp (-(2*n+b))

theorem to_cut (b : ℝ) : Tendsto (delta b) atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨Real.tendsto_exp_atBot.comp ?_, Eventually.of_forall (fun n => Real.exp_pos _)⟩
  apply tendsto_neg_atTop_atBot.comp
  apply tendsto_atTop.2
  intro x
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ((x-b)/2))] with n h
  change (x-b)/2 ≤ (n:ℝ) at h
  change x ≤ 2*(n:ℝ)+b
  linarith only [h]

theorem oscillating_step (j : ℕ) (x : ℝ) :
    oscillation (j+1) (Real.exp (-x)) -
      oscillation j (Real.exp 1 * Real.exp (-x)) = 1 - Real.cos (Real.pi*x) := by
  unfold oscillation
  rw [← Real.exp_add, one_div, one_div, ← Real.exp_neg, ← Real.exp_neg,
    Real.log_exp, Real.log_exp, neg_neg, show Real.pi * -(1 + -x) =
      Real.pi*x - Real.pi by ring, Real.cos_sub_pi]
  ring

theorem even_cut (j n : ℕ) :
    oscillation (j+1) (delta 0 n) - oscillation j (Real.exp 1 * delta 0 n) = 0 := by
  rw [delta,oscillating_step,show Real.pi*(2*(n:ℝ)+0) = n*(2*Real.pi) by ring,
    Real.cos_nat_mul_two_pi, sub_self]

theorem odd_cut (j n : ℕ) :
    oscillation (j+1) (delta 1 n) - oscillation j (Real.exp 1 * delta 1 n) = 2 := by
  rw [delta,oscillating_step,show Real.pi*(2*(n:ℝ)+1) = n*(2*Real.pi)+Real.pi by ring,
    Real.cos_add_pi, Real.cos_nat_mul_two_pi]
  norm_num

theorem no_step (j : ℕ) (u : ℝ) :
    ¬ Tendsto (fun d => oscillation (j+1) d - oscillation j (Real.exp 1 * d))
      (𝓝[>] (0:ℝ)) (𝓝 u) := by
  intro t
  have e : u = 0 := tendsto_nhds_unique (t.comp (to_cut 0))
    (tendsto_const_nhds.congr (fun n => (even_cut j n).symm))
  have o : u = 2 := tendsto_nhds_unique (t.comp (to_cut 1))
    (tendsto_const_nhds.congr (fun n => (odd_cut j n).symm))
  linarith only [e,o]

end MarkedProduct

#print axioms MarkedProduct.within_half
#print axioms MarkedProduct.to_cut
#print axioms MarkedProduct.oscillating_step
#print axioms MarkedProduct.even_cut
#print axioms MarkedProduct.odd_cut
#print axioms MarkedProduct.no_step
