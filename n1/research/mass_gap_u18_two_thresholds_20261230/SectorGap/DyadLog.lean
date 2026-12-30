import SectorGap.DyadMoment
import Mathlib.Analysis.PSeries

/-!
# One explicit choice of weights

For n = 2^m the permitted scale gains a factor m+1. The powers
in the test come directly from the moment of order 2n.
-/

noncomputable section
namespace SectorGap.Defect
open Filter
open scoped InnerProductSpace

theorem harmonic {C : ℝ} (hc : 0 < C) :
    ¬ Summable fun m : ℕ => (C * ((m:ℝ)+1))⁻¹ := by
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine (h.mul_left C).congr (fun m => ?_)
  push_cast
  field_simp

theorem logarithmic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Module.End ℂ E} {x : E} {C : ℝ} (hc : 0 < C)
    (b : ∀ᶠ m : ℕ in atTop, (⟪x,(D^(2*size m)) x⟫_ℂ).re ≤
      (C * ((m:ℝ)+1) * (size m : ℝ))^(4*size m)) : Read D x := by
  refine ⟨fun m => (C*((m:ℝ)+1))⁻¹,fun _ => by positivity,harmonic hc,1,zero_le_one,?_⟩
  filter_upwards [b] with m h
  have p : 0 < C * ((m:ℝ)+1) := by positivity
  apply le_trans (mul_le_mul_of_nonneg_right h (pow_nonneg (inv_pos.mpr p).le _))
  rw [← mul_pow,mul_right_comm,mul_inv_cancel₀ p.ne',one_mul,one_mul]

#print axioms SectorGap.Defect.harmonic
#print axioms SectorGap.Defect.logarithmic
end SectorGap.Defect
