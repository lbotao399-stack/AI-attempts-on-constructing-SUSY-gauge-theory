import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Spatial
set_option maxHeartbeats 1000000

open Finset

variable {ι : Type*}

/-- After clipping, two distinct old sites cannot both have lost more
than half their old nearest-neighbor distances. Ties are allowed. -/
theorem single_loss (s : Finset ι) (a d : ι → ℝ)
    (tri : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ≤ d i + d j)
    (i : ι) (hi : i ∈ s) (bad : 2*d i < a i) :
    ∀ j ∈ s, j ≠ i → a j ≤ 2*d j := by
  intro j hj h
  linarith [tri i hi j hj (Ne.symm h),tri j hj i hi h]

/-- The price of appending an arbitrary site, including a repetition.
The old nearest distances are a and d measures distance to the new site.
In fact r only needs to be a lower bound for the latter. -/
theorem append_site [DecidableEq ι] (s : Finset ι) (a d : ι → ℝ) (r : ℝ)
    (rp : 0 ≤ r) (ru : r ≤ 1)
    (ap : ∀ i ∈ s, 0 ≤ a i) (au : ∀ i ∈ s, a i ≤ 1)
    (rd : ∀ i ∈ s, r ≤ d i)
    (tri : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ≤ d i + d j) :
    (∏ i ∈ s, a i) * r ≤ (2:ℝ)^s.card * ∏ i ∈ s, min (a i) (d i) := by
  have upper : (∏ i ∈ s, 2*min (a i) (d i)) =
      (2:ℝ)^s.card * ∏ i ∈ s, min (a i) (d i) := by
    rw [prod_mul_distrib, prod_const]
  have good : ∀ i ∈ s, a i ≤ 2*d i → a i ≤ 2*min (a i) (d i) := by
    intro i hi h
    rcases min_choice (a i) (d i) with g|g <;> rw [g] <;> linarith [ap i hi]
  rw [← upper]
  by_cases h : ∃ i ∈ s, 2*d i < a i
  · obtain ⟨i,hi,bi⟩ := h
    have hri : (∏ j ∈ s, if i=j then r else 1) = r := by simp [hi]
    conv_lhs => rhs; rw [← hri]
    rw [← prod_mul_distrib]
    apply prod_le_prod
    · intro j hj
      exact mul_nonneg (ap _ hj) (by split <;> positivity)
    intro j hj
    by_cases ji : j = i
    · subst j
      simp only [if_true]
      have har : a i * r ≤ r := by simpa using mul_le_mul_of_nonneg_right (au i hi) rp
      have di := rd i hi
      rw [min_eq_right (by linarith : d i ≤ a i)]
      linarith
    rw [if_neg (Ne.symm ji),mul_one]
    exact good _ hj (single_loss s a d tri i hi bi _ hj ji)
  · push_neg at h
    have nn : 0 ≤ ∏ i ∈ s, a i := prod_nonneg ap
    calc
      _ ≤ ∏ i ∈ s, a i := by simpa using mul_le_mul_of_nonneg_left ru nn
      _ ≤ _ := prod_le_prod ap fun i hi => good i hi (h i hi)

/-- Iterate with no assumption on the order in which sites are inserted. -/
theorem all_sites (a d : ℕ → ℕ → ℝ) (r : ℕ → ℝ)
    (rp : ∀ n, 0 ≤ r n) (ru : ∀ n, r n ≤ 1)
    (ap : ∀ n i, i < n → 0 ≤ a n i) (au : ∀ n i, i < n → a n i ≤ 1)
    (rd : ∀ n i, i < n → r n ≤ d n i)
    (tri : ∀ n i, i < n → ∀ j, j < n → i ≠ j → a n i ≤ d n i + d n j)
    (update : ∀ n i, i < n → a (n+1) i = min (a n i) (d n i))
    (new : ∀ n, a (n+1) n = r n) (m : ℕ) :
    (∏ i ∈ range m, r i)^2 ≤ (2:ℝ)^(m.choose 2) * ∏ i ∈ range m, a m i := by
  induction m with
  | zero => simp
  | succ n ih =>
    have eq : (∏ i ∈ range n, a (n+1) i) = ∏ i ∈ range n, min (a n i) (d n i) :=
      prod_congr rfl fun i hi => update n i (mem_range.mp hi)
    have h := append_site (range n) (a n) (d n) (r n) (rp n) (ru n)
      (fun i hi => ap n i (mem_range.mp hi)) (fun i hi => au n i (mem_range.mp hi))
      (fun i hi => rd n i (mem_range.mp hi))
      (fun i hi j hj => tri n i (mem_range.mp hi) j (mem_range.mp hj))
    rw [card_range] at h
    rw [prod_range_succ,prod_range_succ,eq,new,Nat.choose_succ_succ,Nat.choose_one_right,
      pow_add,mul_pow]
    calc
      _ ≤ ((2:ℝ)^(n.choose 2) * ∏ i ∈ range n, a n i) * r n^2 :=
        mul_le_mul_of_nonneg_right ih (sq_nonneg _)
      _ = (2:ℝ)^(n.choose 2) * ((∏ i ∈ range n, a n i) * r n) * r n := by ring
      _ ≤ (2:ℝ)^(n.choose 2) * (2^n * ∏ i ∈ range n, min (a n i) (d n i)) * r n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (rp n)
      _ = _ := by ring

#print axioms Overlap.Spatial.single_loss
#print axioms Overlap.Spatial.append_site
#print axioms Overlap.Spatial.all_sites

end Overlap.Spatial
