import XuGap.WardAdaptiveLayers

/-!
# Binomial control for every retained coefficient under a single count test
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (p : ℕ)

theorem layer_to_top {s t L : ℝ} (hs : 0 < s) (hl : 0 ≤ L) (h : s^(2*p) = L*t^(2*p))
    {q : ℕ} (hc : q ≤ count A p s) (k : ℕ) (hk : k ≤ q) :
    layer A p t k ≤ (q.choose k:ℝ) * L^(q-k) * layer A p t q := by
  induction hk using Nat.decreasingInduction with
  | self => simp
  | of_succ k hlt ih =>
    have hd : 0 < (q:ℝ)-k := sub_pos.mpr (by exact_mod_cast hlt)
    have hc' : (q.choose (k+1):ℝ) * (k+1:ℝ) = (q.choose k:ℝ) * ((q:ℝ)-k) := by
      have e := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq q k)
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (Nat.le_of_succ_le hlt)] using e
    apply le_of_mul_le_mul_left _ hd
    refine (adjacent A p hs hl h hc k).trans ?_
    refine (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ L * (k+1:ℝ))).trans_eq ?_
    rw [show q-k = q-(k+1)+1 by omega,pow_succ]
    linear_combination L * L^(q-(k+1)) * layer A p t q * hc'

theorem layer_sum (t : ℝ) (q : ℕ) :
    retained A p q t = ∑ k ∈ Finset.range (q+1), layer A p t k := by
  unfold retained layer
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp only [Finset.mem_range,Nat.lt_succ_iff]
  split <;> simp

theorem to_top {s t L : ℝ} (hs : 0 < s) (hl : 0 ≤ L) (h : s^(2*p) = L*t^(2*p))
    {q : ℕ} (hc : q ≤ count A p s) :
    retained A p q t ≤ (1+L)^q * layer A p t q := by
  rw [layer_sum,add_pow,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  refine (layer_to_top A p hs hl h hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans_eq ?_
  rw [one_pow]
  ring

#print axioms XuGap.WardAdaptive.layer_to_top
#print axioms XuGap.WardAdaptive.layer_sum
#print axioms XuGap.WardAdaptive.to_top

end XuGap.WardAdaptive
