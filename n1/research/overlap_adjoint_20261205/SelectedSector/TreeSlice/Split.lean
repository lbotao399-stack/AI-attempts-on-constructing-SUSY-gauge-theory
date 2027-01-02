import TreeSlice.Comparison

/-! The two profiles of (10.10) give an exact finite partition of unity with a separate factor at every physical location. -/
namespace XuGap.TreeSlice
noncomputable section
open scoped BigOperators


open FrozenLog (Profile)
open Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] (χ : Profile)
    {b t r : ℝ} {w : ι → ℝ} {s : Finset ι} {i : ι}

def small (b r : ℝ) := χ.χ ((r/b)^2)

def weight (b : ℝ) (w : ι → ℝ) (s : Finset ι) :=
  (∏ i ∈ s, (1-small χ b (w i))) *
    ∏ i ∈ Finset.univ \ s, small χ b (w i)

theorem nonnegative (b : ℝ) (w : ι → ℝ) (s : Finset ι) : 0 ≤ weight χ b w s :=
  mul_nonneg (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr (χ.one _)))
    (Finset.prod_nonneg (fun _ _ => χ.nonneg _))

theorem partition (b : ℝ) (w : ι → ℝ) :
    ∑ s ∈ Finset.univ.powerset, weight χ b w s = 1 := by
  unfold weight
  rw [← Finset.prod_add (fun i => 1-small χ b (w i)) (fun i => small χ b (w i))]
  simp

theorem nonzero (h : weight χ b w s ≠ 0) (a : i ∉ s) : small χ b (w i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) _
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,a⟩)

theorem large (h : weight χ b w s ≠ 0) (a : i ∈ s) : 1-small χ b (w i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h) _ a

theorem outside (hb : 0 < b) (h : small χ b r ≠ 0) : r < 2*b := by
  rw [← div_lt_iff₀ hb]
  by_contra! n
  exact h (χ.zero _ (by nlinarith))

theorem inside (hb : 0 < b) (hr : 0 ≤ r) (h : 1-small χ b r ≠ 0) : b < r := by
  by_contra! n
  have v := (div_le_one hb).mpr n
  exact h (sub_eq_zero.mpr (χ.active _ (sq_nonneg _) (by
    nlinarith [div_nonneg hr hb.le])).symm)

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.small
#print axioms XuGap.TreeSlice.weight
#print axioms XuGap.TreeSlice.nonnegative
#print axioms XuGap.TreeSlice.partition
#print axioms XuGap.TreeSlice.nonzero
#print axioms XuGap.TreeSlice.large
#print axioms XuGap.TreeSlice.outside
#print axioms XuGap.TreeSlice.inside
