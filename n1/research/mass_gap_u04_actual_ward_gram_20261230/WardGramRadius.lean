import XuGap.WardGramConvex
import XuGap.WardGramMoment

/-!
# Uniform change estimate with no loss depending on the filter power
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

theorem radius_increment {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    {p : ℕ} {x y : ℝ} (hp : 0 < p) (hy : 0 < y) (hx : 0 ≤ x) (hle : x ≤ y) :
    pressure A p (y^2) - pressure A p (x^2) ≤
      (1-x/y) * (pressure A p (y^2) * count A p (y^2)) := by
  have ht := pow_pos hy 2
  have hu := pressure_pos A p ht
  have he : (pressure A p (x^2) / pressure A p (y^2)) ^ (4*p) =
      ∏ i, (1 - (1-(x/y)^(4*p)) * fraction A p (y^2) i) := by
    rw [div_pow,pressure_pow A hp,pressure_pow A hp,← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl ?_
    intro i _
    have h := fraction_change A (s := x^2) p ht i
    rw [← div_pow,← pow_mul,show 2*(2*p) = 4*p by omega] at h
    linarith only [h]
  have hl := split_power _ (fun i => (fraction_range _ _ _ ht i).1)
    (fun i => (fraction_range _ _ _ ht i).2) (by positivity : 0 < 4*p)
    (div_nonneg (pressure_nonneg _ _ _) hu.le) (div_nonneg hx hy.le)
    ((div_le_one hy).mpr hle) he
  have hb := mul_le_mul_of_nonneg_right hl hu.le
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hu.ne'] at hb
  exact hb.trans_eq (by rw [count];ring)

variable {n : ℕ} [NeZero n] (β m : ℝ) {p : ℕ}

theorem radius_change {x y : ℝ} (hp : 0 < p) (hy : 0 < y) (hx : 0 ≤ x) (hle : x ≤ y) :
    comparison β m p (y^2) n - comparison β m p (x^2) n ≤
      (1-x/y) * moment β m p (y^2) n := by
  have hi := density_integrable (n := n) β m p (y^2)
  have hj := density_integrable (n := n) β m p (x^2)
  have hk := measured_integrable (n := n) β m p (y^2) (pow_pos hy 2)
  rw [comparison,comparison,← integral_sub hi hj,moment,← integral_const_mul]
  refine integral_mono (hi.sub hj) (hk.const_mul _) ?_
  intro U
  simp only [Pi.sub_apply,measuredCount,density,← mul_sub]
  apply (mul_le_mul_of_nonneg_left (radius_increment (kernel U m) hp hy hx hle)
    (density_nonneg β U)).trans
  exact le_of_eq (by ring)

#print axioms XuGap.WardGram.radius_increment
#print axioms XuGap.WardGram.radius_change

end XuGap.WardGram
