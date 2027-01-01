import ChargeLimit.DampRange

/-! Restrict a pair of inputs to the exact dependence cube before applying an unnormalized Euclidean estimate. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

variable {n : ℕ} {i j : Index N} {X Y : Field N}

def splice (i : Index N) (n : ℕ) (X Y : Field N) : Field N :=
  fun j => if j ∈ cube i n then X j else Y j

lemma splice_eq (h : Near n i j) (X Y : Field N) : splice i n X Y j = X j := if_pos h.mem

lemma splice_le (i : Index N) (n : ℕ) (hx : ‖X‖ ≤ r) (hy : ‖Y‖ ≤ r) :
    ‖splice i n X Y‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr fun j => ?_
  unfold splice
  split
  · exact (norm_le_pi_norm X j).trans hx
  exact (norm_le_pi_norm Y j).trans hy

lemma entry (X : Field N) (i : Index N) : X i ^ 2 ≤ sq X :=
  Finset.single_le_sum (f:=fun j => X j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma splice_sq (i : Index N) (n : ℕ) (X Y : Field N) :
    sq (splice i n X Y - Y) ≤ ((cube i n).card : ℝ) * ‖X-Y‖^2 := by
  unfold sq
  rw [← Finset.sum_subset (Finset.subset_univ (cube i n)) (by
    intro j _ hj
    rw [Pi.sub_apply,splice,if_neg hj,sub_self]
    norm_num)]
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact
    (Finset.sum_le_sum (s:=cube i n) (f:=fun j => ((splice i n X Y - Y) j)^2)
      (g:=fun _ => ‖X-Y‖^2) fun j hj => by
        rw [Pi.sub_apply,splice,if_pos hj,← Pi.sub_apply]
        exact sq_le_sq.mpr (by
          rw [← Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
          exact norm_le_pi_norm _ j))

def count (n : ℕ) := 12 * (2 * (n:ℝ) + 1)^2

lemma count_pos (n : ℕ) : 0 < count n := by unfold count; positivity

lemma cube_le (i : Index N) (n : ℕ) : ((cube i n).card:ℝ) ≤ (count n)^2 := by
  have h : ((cube i n).card:ℝ) ≤ 12 * (2*(n:ℝ)+1)^4 := by exact_mod_cast growth i n
  unfold count
  linarith [show 0 ≤ (2*(n:ℝ)+1)^4 by positivity]

lemma localized {f : Field N → Field N} (hr : 0 ≤ r)
    (i : Index N) (n : ℕ) (X Y : Field N)
    (h : sq (f (splice i n X Y) - f Y) ≤ r^2 * sq (splice i n X Y-Y))
    (he : f (splice i n X Y) i = f X i) :
    |f X i - f Y i| ≤ count n * r * ‖X-Y‖ := by
  have hu := (entry (f (splice i n X Y)-f Y) i).trans h
  rw [Pi.sub_apply,he] at hu
  have hd := (splice_sq i n X Y).trans (mul_le_mul_of_nonneg_right (cube_le i n) (sq_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (count_pos n).le hr) (norm_nonneg _))
  rw [sq_abs]
  exact hu.trans ((mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans (le_of_eq (by ring)))

end ChargeLimit.Chart
