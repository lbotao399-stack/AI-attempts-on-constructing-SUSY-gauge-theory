import SectorGap.DyadProduct
import SectorGap.Stieltjes

/-!
# A divergent-weight form of the Stieltjes test

The comparison uses only integer powers at orders 2^m. The weights
may vanish on any subsequence. The prefactor is independent of m.
-/

noncomputable section
namespace SectorGap.Defect
open Finset Filter
open scoped InnerProductSpace

theorem dyad_impossible {a r w : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hr : 0 < r 0)
    (step : ∀ j, r j ≤ a j ^ 2 * r (j+1)) {B : ℝ} (hb : ∀ n, ∑ j ∈ range n, a j ≤ B)
    (hw : ∀ m, 0 ≤ w m) (div : ¬ Summable w) {K : ℝ} (hk : 0 ≤ K)
    (est : ∀ᶠ m : ℕ in atTop,
      r (size m) * (w m)^(2*size m) ≤ K * (size m : ℝ)^(2*size m)) : False := by
  apply div
  apply Summable.of_norm_bounded_eventually_nat _
    ((buffer_summable ha hb).mul_left (max 1 (K / r 0)))
  filter_upwards [est] with m h
  rw [Real.norm_of_nonneg (hw m)]
  have hn := size_pos m
  apply root_le (n := 2*size m) (by omega) hr (buffer_nonneg ha m)
  let n := size m
  let P := ∏ j ∈ range n, a j
  have first : r 0 ≤ P^2 * r n := by
    simpa only [zero_add] using product_iterate step 0 n
  have cp : 0 ≤ P := prod_nonneg fun _ _ => (ha _).le
  calc
    _ ≤ P^2 * (r n * (w m)^(2*n)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right first (pow_nonneg (hw m) _)
    _ ≤ P^2 * (K * (n : ℝ)^(2*n)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = K * (P * (n : ℝ)^n)^2 := by rw [pow_mul' _ 2 n,mul_pow]; ring
    _ ≤ K * ((buffer a m)^n)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (buffer_product ha m) _) hk
    _ = _ := by rw [pow_mul' _ 2 (size m)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Module.End ℂ E} {x : E} {f : E →L[ℂ] ℂ}

def Sparse (D : Module.End ℂ E) (x : E) : Prop :=
  ∃ w : ℕ → ℝ, (∀ m, 0 ≤ w m) ∧ ¬ Summable w ∧ ∃ K ≥ (0:ℝ),
    ∀ᶠ m : ℕ in atTop,
      ‖(D^(size m)) x‖ * (w m)^(2*size m) ≤ K * (size m : ℝ)^(2*size m)

theorem Failure.sparse (q : Failure D x f) (g : Sparse D x) : False := by
  obtain ⟨w,hw,div,K,hk,est⟩ := g
  have bound_sum (n : ℕ) : ∑ j ∈ range n, price D x f j ≤ ‖x‖^2 / ‖f x‖^2 + ‖f‖^2 := by
    unfold price
    rw [sum_add_distrib]
    exact add_le_add (q.second n) (budget D x f n)
  refine dyad_impossible (fun n => add_pos_of_pos_of_nonneg
    (inv_pos.mpr (q.mass_pos n)) (sq_nonneg _)) q.start q.step bound_sum hw div
      (show 0 ≤ 2*‖f‖*K by positivity) ?_
  filter_upwards [est] with m h
  have inorm : ‖inc D x f (size m)‖ ≤ 2 * ‖f‖ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bound D x f _) (bound D x f _))
  have br : residual D x f (size m) ≤ 2 * ‖f‖ * ‖(D^(size m)) x‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right inorm (norm_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right br (pow_nonneg (hw m) _))
  rw [mul_assoc,mul_assoc (2 * ‖f‖) K]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem cyclic_sparse (symm : ∀ y z, ⟪D y,z⟫_ℂ = ⟪y,D z⟫_ℂ)
    (pos : ∀ y, ‖y‖^2 ≤ (⟪y,D y⟫_ℂ).re) (g : Sparse D x)
    (zero : ∀ n : ℕ, f ((D^(n+1)) x) = 0) : f x = 0 := by
  by_contra bad
  exact Failure.sparse ⟨symm,pos,zero,bad⟩ g

#print axioms SectorGap.Defect.dyad_impossible
#print axioms SectorGap.Defect.Failure.sparse
#print axioms SectorGap.Defect.cyclic_sparse
end SectorGap.Defect
