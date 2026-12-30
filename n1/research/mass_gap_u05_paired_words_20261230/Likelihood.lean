import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Symmetric likelihood bounds, valid also on the common zero set. The norm used below is the full integral of the absolute difference. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {p q : Ω → ℝ} {e : ℝ}

theorem exp_slope (he : 0 ≤ e) :
    (2 - e) * Real.exp e ≤ 2 + e := by
  let f := fun t => (t - 2) * Real.exp t + t
  have hm : Monotone f := by
    have hd (t : ℝ) : HasDerivAt f (1 * Real.exp t + (t - 2) * Real.exp t + 1) t :=
      (((hasDerivAt_id' t).sub_const 2).mul (Real.hasDerivAt_exp t)).add (hasDerivAt_id' t)
    apply monotone_of_hasDerivAt_nonneg hd
    intro t
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    change 0 ≤ 1 * Real.exp t + (t - 2) * Real.exp t + 1
    linarith
  have h := hm he
  simp only [f,Real.exp_zero] at h
  linarith

structure Likelihood (e a b : ℝ) : Prop where
  radius : 0 ≤ e
  left : 0 ≤ a
  right : 0 ≤ b
  upper : a ≤ Real.exp e * b
  lower : b ≤ Real.exp e * a

variable {a b c d r : ℝ}

theorem Likelihood.symm (h : Likelihood e a b) : Likelihood e b a :=
  ⟨h.radius,h.right,h.left,h.lower,h.upper⟩

theorem Likelihood.refl (ha : 0 ≤ a) : Likelihood 0 a a := by
  exact ⟨le_rfl,ha,ha,by simp,by simp⟩

theorem Likelihood.mono (h : Likelihood e a b) (hr : e ≤ r) :
    Likelihood r a b :=
  ⟨h.radius.trans hr,h.left,h.right,
    h.upper.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr) h.right),
    h.lower.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr) h.left)⟩

theorem Likelihood.mul (h : Likelihood e a b) (k : Likelihood r c d) :
    Likelihood (e+r) (a*c) (b*d) := by
  refine ⟨add_nonneg h.radius k.radius,mul_nonneg h.left k.left,mul_nonneg h.right k.right,?_,?_⟩
  · rw [Real.exp_add,mul_mul_mul_comm]
    exact mul_le_mul h.upper k.upper k.left (h.left.trans h.upper)
  · rw [Real.exp_add,mul_mul_mul_comm]
    exact mul_le_mul h.lower k.lower k.right (h.right.trans h.lower)

theorem Likelihood.one_way (h : Likelihood e a b) : a - b ≤ e/2 * (a+b) := by
  have hl : (2 - e) * a ≤ (2 + e) * b := by
    rcases le_total e 2 with he | he
    · have ht := mul_le_mul_of_nonneg_left h.upper (sub_nonneg.mpr he)
      rw [← mul_assoc] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right (exp_slope h.radius) h.right)
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) h.left).trans
        (mul_nonneg (by linarith) h.right)
  linarith

theorem Likelihood.price (h : Likelihood e a b) : |a-b| ≤ e/2 * (a+b) :=
  abs_sub_le_iff.mpr ⟨h.one_way,by rw [add_comm a]; exact h.symm.one_way⟩

#print axioms PairedWords.exp_slope
#print axioms PairedWords.Likelihood
#print axioms PairedWords.Likelihood.symm
#print axioms PairedWords.Likelihood.refl
#print axioms PairedWords.Likelihood.mono
#print axioms PairedWords.Likelihood.mul
#print axioms PairedWords.Likelihood.one_way
#print axioms PairedWords.Likelihood.price

end PairedWords
end
