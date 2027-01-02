import ExactContacts.LocalMean

/-!
# Charging failed local flatness against a continuous plaquette penalty
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {t L B : ℝ} {K : ℕ}
omit [NeZero n]

def cost (F : Config n → ℂ) (P : Config n → ℝ) (s : ℝ) (U : Config n) : ℂ :=
  ((s*‖F U‖ + P U : ℝ) : ℂ)

variable {F : Config n → ℂ} {P : Config n → ℝ} {s : Finset (Link n)}

theorem cost_norm (F : Config n → ℂ) (p : ∀ U, 0 ≤ P U) (w : 0 ≤ t) (U : Config n) :
    ‖cost F P t U‖ = t*‖F U‖ + P U :=
  Complex.norm_of_nonneg (add_nonneg (by positivity) (p U))

theorem cost_continuous (t : ℝ) (a : Continuous F) (b : Continuous P) :
    Continuous (cost F P t) :=
  Complex.continuous_ofReal.comp ((continuous_const.mul a.norm).add b)

theorem cost_supported (t : ℝ) (a : Supported s F)
    (b : ∀ U V, (∀ l ∈ s, U l = V l) → P U = P V) :
    Supported s (cost F P t) := by
  intro U V e
  rw [cost,cost,a U V e,b U V e]

theorem cost_probe (F : Config n → ℂ) (p : ∀ U, 0 ≤ P U) (w : 0 ≤ t)
    (l : 0 ≤ L) (U : Config n) :
    probe L 1 (cost F P t U) ≤ probe L t (F U) := by
  rw [probe,probe,Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ l
  rw [damp,damp,Real.exp_le_exp,cost_norm F p w,one_mul,neg_le_neg_iff]
  exact le_add_of_nonneg_right (p _)

theorem costly_probe [NeZero J] (F : Config n → ℂ) (p : ∀ U, 0 ≤ P U) (w : 0 ≤ t)
    (l : 0 ≤ L) (h : sufficient d K J L) (U : Config n) (j : J ≤ P U) :
    probe L 1 (cost F P t U) ≤ 2 := by
  have a := probe_le l (zero_le_one) (cost F P t U)
  have b : Real.exp L * L ≤ J := (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (by positivity))).trans h
  have y : J ≤ Real.exp ‖cost F P t U‖ := by
    have u : P U ≤ ‖cost F P t U‖ := by
      rw [cost_norm F p w]; exact le_add_of_nonneg_left (by positivity)
    exact (j.trans u).trans (by linarith only [Real.add_one_le_exp ‖cost F P t U‖])
  rw [damp,one_mul,Real.exp_neg,←div_eq_mul_inv] at a
  exact a.trans ((add_le_add_left ((div_le_one (Real.exp_pos _)).mpr (b.trans y)) _).trans_eq
    (by norm_num))

end ExactContacts.Fluctuation
