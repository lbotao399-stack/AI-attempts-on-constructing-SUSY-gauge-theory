import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
open Filter
namespace XuGap.NativeSchwartz
theorem originalU05OSContractionScalar851 (q : ℕ → ℝ) (C a : ℝ) (ha : 0 ≤ a)
    (hpos : ∀ n, 0 ≤ q n) (hbound : ∀ n, q n ≤ C)
    (hCS : ∀ n, q n ^ 2 ≤ a*q (n+1)) :
    ∀ n, q n ≤ a := by
  intro n
  by_cases h : a = 0
  · have hh := hCS n
    rw [h,zero_mul] at hh
    have he : q n = 0 := by nlinarith [sq_nonneg (q n)]
    rw [he,h]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
    by_contra! hn
    let r := q n/a
    have hr : 1 < r := (lt_div_iff₀ hap).2 (by simpa using hn)
    have hstep (j : ℕ) : r^(j+1)*a ≤ q (n+j) := by
      induction j with
      | zero =>
        simp [r,div_mul_cancel₀ _ hap.ne']
      | succ j ih =>
        have hp : 0 ≤ r := by linarith
        have hh : q (n+j) * r ≤ q (n+j+1) := by
          have hrq : r*a ≤ q (n+j) := by
            calc
              r*a ≤ r^(j+1)*a := by
                apply mul_le_mul_of_nonneg_right _ ha
                have hq : 1 ≤ r^j := one_le_pow₀ hr.le
                rw [pow_succ]
                nlinarith [mul_nonneg (sub_nonneg.mpr hq) hp]
              _ ≤ _ := ih
          have hx := mul_le_mul_of_nonneg_right hrq (hpos (n+j))
          have hs := hCS (n+j)
          have hx' : (q (n+j)*r)*a ≤ a*q (n+j+1) := by
            calc
              _ = (r*a)*q (n+j) := by ring
              _ ≤ q (n+j)^2 := by nlinarith
              _ ≤ _ := hs
          exact le_of_mul_le_mul_right (by simpa [mul_comm a] using hx') hap
        rw [Nat.add_succ]
        calc
          r^(j+1+1)*a = (r^(j+1)*a)*r := by rw [pow_succ];ring
          _ ≤ q (n+j)*r := mul_le_mul_of_nonneg_right ih hp
          _ ≤ _ := hh
    have hlim := tendsto_pow_atTop_atTop_of_one_lt hr
    obtain ⟨j,hj⟩ := (hlim.eventually (eventually_gt_atTop (C/a))).exists
    have hq := hstep j
    have hpowgt : C/a < r^(j+1) := by
      apply hj.trans_le
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg (by linarith) _) hr.le
    exact (not_lt_of_ge (hbound (n+j))) (((div_lt_iff₀ hap).mp hpowgt).trans_le hq)
#print axioms originalU05OSContractionScalar851
end XuGap.NativeSchwartz
