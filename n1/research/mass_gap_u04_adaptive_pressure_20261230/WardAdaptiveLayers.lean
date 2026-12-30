import XuGap.WardAdaptiveFlux

/-!
# Adjacent coefficient comparison on crossing an effective-count level
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (p : ℕ)

def layer (t : ℝ) (k : ℕ) :=
  ∑ u : Finset I, monomial A p t u * (if u.card = k then 1 else 0)

theorem layer_nn (t : ℝ) (k : ℕ) : 0 ≤ layer A p t k :=
  Finset.sum_nonneg fun u _ => mul_nonneg (monomial_nn _ _ _ _) (by split <;> norm_num)

theorem layer_cap {s L : ℝ} (hs : 0 < s) (hl : 0 ≤ L) (k : ℕ) (u : Finset I) :
    (∑ i ∈ u, (fraction A p s i * (if u.card = k then 1 else 0) +
      L * (1-fraction A p s i) * (if u.card-1 = k then 1 else 0))) ≤
    (k:ℝ) * (if u.card = k then 1 else 0) +
      L * (k+1:ℝ) * (if u.card = k+1 then 1 else 0) := by
  by_cases h : u = ∅
  · rw [h, Finset.sum_empty]
    split <;> split <;> positivity
  have hp : 0 < u.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  calc
    _ ≤ ∑ _i ∈ u, ((if u.card = k then 1 else 0) +
        L * (if u.card-1 = k then 1 else 0)) := by
      refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
      · exact mul_le_of_le_one_left (by split <;> norm_num) (fraction_range A p s hs i).2
      · apply mul_le_mul_of_nonneg_right _ (by split <;> norm_num)
        exact mul_le_of_le_one_right hl (sub_le_self 1 (fraction_range A p s hs i).1)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      by_cases he : u.card = k+1
      · rw [if_pos he, if_pos (show u.card-1=k by omega), if_neg (show u.card ≠ k by omega),he]
        push_cast
        ring
      rw [if_neg he,if_neg (show u.card-1≠k by omega)]
      split <;> simp_all

theorem adjacent {s t L : ℝ} (hs : 0 < s) (hl : 0 ≤ L) (h : s^(2*p) = L*t^(2*p))
    {q : ℕ} (hc : q ≤ count A p s) (k : ℕ) :
    ((q:ℝ)-k) * layer A p t k ≤ L * (k+1:ℝ) * layer A p t (k+1) := by
  rw [sub_mul,sub_le_iff_le_add',add_comm]
  refine (mul_le_mul_of_nonneg_right hc (layer_nn A p t k)).trans ?_
  unfold layer
  rw [flux A p hs h (fun b => if b=k then 1 else 0),Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  exact (mul_le_mul_of_nonneg_left (layer_cap A p hs hl k u) (monomial_nn _ _ _ _)).trans_eq
    (by ring)

#print axioms XuGap.WardAdaptive.layer
#print axioms XuGap.WardAdaptive.layer_nn
#print axioms XuGap.WardAdaptive.layer_cap
#print axioms XuGap.WardAdaptive.adjacent

end XuGap.WardAdaptive
