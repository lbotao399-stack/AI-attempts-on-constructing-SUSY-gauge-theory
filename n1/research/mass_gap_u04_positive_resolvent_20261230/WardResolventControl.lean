import XuGap.WardResolventDeficit

/-!
# A criterion with the true two-mass scalar

The deterministic test is a difference of log partition functions
minus a physical derivative. The radius changes by a fixed factor.
Neither estimate assumes a uniform sign for this scalar.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured.Sea XuGap.WardGram
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m t : ℝ)

def balance (n : ℕ) [NeZero n] :=
  Real.log (total n β (testMass m t)) - Real.log (total n β m) - baseline β m t n

def normalized (p : ℕ) (t : ℝ) (n : ℕ) [NeZero n] :=
  comparison β m p t n / total n β m

theorem scalar_split (e : Even n) (ht : 0 < t) (h : 0 < total n β m) :
    scalar β m t n / total n β m = Real.exp (balance β m t n) := by
  rw [balance,Real.exp_sub,Real.exp_sub,Real.exp_log h,
    Real.exp_log (total_pos _ _ e (testMass_pos _ ht)),
    scalar,Real.exp_neg,← div_eq_mul_inv,div_right_comm]

theorem criterion (e : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : 0 < t)
    (h : 0 < total n β m) :
    normalized β m 2 (bottom 1 t) n ≤
      cost (slotCount n) t * (Real.exp (balance β m t n) * deficit β m t n) ∧
    Real.exp (balance β m t n) * deficit β m t n ≤ normalized β m 2 (top t) n := by
  rw [← scalar_split β m t e ht h, div_mul_eq_mul_div, ← mul_div_assoc]
  have p := physical_test β m t e hm hm' ht
  exact ⟨div_le_div_of_nonneg_right p.1 h.le,div_le_div_of_nonneg_right p.2 h.le⟩

theorem forward (e : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : 0 < t)
    (h : 0 < total n β m) {B L : ℝ}
    (hb : balance β m t n ≤ B) (hl : deficit β m t n ≤ L) :
    normalized β m 2 (bottom 1 t) n ≤ cost (slotCount n) t * (Real.exp B * L) :=
  (criterion β m t e hm hm' ht h).1.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr hb) hl
      (deficit_nn _ _ _) (Real.exp_pos _).le) (cost_pos _ _).le)

theorem necessary (e : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : 0 < t)
    (h : 0 < total n β m) {B L : ℝ}
    (hb : -B ≤ balance β m t n) (hl : normalized β m 2 (top t) n ≤ L) :
    deficit β m t n ≤ Real.exp B * L := by
  rw [← div_le_iff₀' (Real.exp_pos B), div_eq_inv_mul,← Real.exp_neg]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb)
    (deficit_nn _ _ _)).trans ((criterion β m t e hm hm' ht h).2.trans hl)

#print axioms XuGap.WardResolvent.balance
#print axioms XuGap.WardResolvent.normalized
#print axioms XuGap.WardResolvent.scalar_split
#print axioms XuGap.WardResolvent.criterion
#print axioms XuGap.WardResolvent.forward
#print axioms XuGap.WardResolvent.necessary

end XuGap.WardResolvent
