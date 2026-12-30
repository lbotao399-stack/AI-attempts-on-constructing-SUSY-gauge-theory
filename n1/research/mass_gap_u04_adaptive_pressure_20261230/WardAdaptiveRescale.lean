import XuGap.WardAdaptiveBinomial
import XuGap.WardAdaptiveTail

/-!
# Exact scaling by degree and the first crossing bound
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (p : ℕ)

theorem rescale {t b H : ℝ} (h : b^(2*p) = H * t^(2*p)) (k : ℕ) :
    layer A p b k = H^k * layer A p t k := by
  rw [layer,layer,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split
  · rename_i hu
    rw [monomial_formula,monomial_formula,h,mul_pow,hu]
    ring
  simp

theorem top_le (b : ℝ) (q : ℕ) : layer A p b q ≤ retained A p q b := by
  rw [layer_sum]
  exact Finset.single_le_sum (f := layer A p b) (fun k _ => layer_nn A p b k)
    (Finset.mem_range.mpr (Nat.lt_succ_self _))

theorem sum_le_total (t : ℝ) (q : ℕ) :
    retained A p q t ≤ ∑ u, monomial A p t u := by
  apply Finset.sum_le_sum
  intro u _
  split
  · exact le_rfl
  exact monomial_nn _ _ _ _

theorem scaled_upper {t b H : ℝ} (hH : 1 ≤ H) (h : b^(2*p) = H * t^(2*p)) (q : ℕ) :
    retained A p q b ≤ H^q * ∑ u, monomial A p t u := by
  have hh : 0 ≤ H := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_total A p t q) (pow_nonneg hh q))
  rw [layer_sum,layer_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [rescale A p h k]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (layer_nn _ _ _ _)

theorem scaled_lower {s t b L H : ℝ} (hs : 0 < s) (ht : 0 < t) (hl : 0 ≤ L)
    (hH : 0 ≤ H) (h : b^(2*p) = H * t^(2*p)) (hx : s^(2*p) = L*t^(2*p))
    {q : ℕ} (hc : q ≤ count A p s) (htc : count A p t ≤ q) :
    H^q * (∑ u, monomial A p t u) ≤ ((q:ℝ)+1)*(1+L)^q * retained A p q b := by
  calc
    _ ≤ H^q * (((q:ℝ)+1) * ((1+L)^q * layer A p t q)) := by
      refine mul_le_mul_of_nonneg_left ((below A p ht htc).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (to_top A p hs hl hx hc) (by positivity)
    _ = ((q:ℝ)+1)*(1+L)^q * layer A p b q := by rw [rescale A p h q]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (top_le A p b q) (by positivity)

#print axioms XuGap.WardAdaptive.rescale
#print axioms XuGap.WardAdaptive.top_le
#print axioms XuGap.WardAdaptive.sum_le_total
#print axioms XuGap.WardAdaptive.scaled_upper
#print axioms XuGap.WardAdaptive.scaled_lower

end XuGap.WardAdaptive
