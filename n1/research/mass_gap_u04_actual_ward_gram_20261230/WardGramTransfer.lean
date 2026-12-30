import XuGap.WardGramReference

/-!
# A single reference vacuum and one mass price per row
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {n k : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (m : ℝ) (f : Fin k → Slot n → ℂ) (D : Kernel (slotCount n))
attribute [local instance] slot_nonzero

theorem reference_uniform (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 ≤ m) (hd : IsUnit D) (h : Dominated (kernel U m) D)
    {C : ℝ} (hc : ‖D⁻¹‖ ≤ C) :
    ‖fieldWord U m k f‖ ≤ Real.sqrt ‖D.det‖ *
      ∏ i, (Real.sqrt C * len (f i)) := by
  apply (reference β U m f D e ha hm hd h).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) ?_
  intro i _
  have hh : len (solve D (orderRows f) i) ≤ C * len (f i) := by
    have h0 := len_mul D⁻¹ (orderRow (f i))
    rw [len_order] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right hc (len_nonneg _))
  have hn := len_nonneg (f i)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hn)
  rw [Real.sq_sqrt (mul_nonneg hn (len_nonneg _)), mul_pow,
    Real.sq_sqrt ((norm_nonneg _).trans hc)]
  exact (mul_le_mul_of_nonneg_left hh hn).trans_eq (by ring)

theorem transfer (e : Even n) (ha : gaugeDensity β U ≠ 0) (hm : 0 ≤ m)
    {t : ℝ} (ht : 0 < t) (hmt : m ≤ t) (ht1 : t ≤ 1) :
    ‖fieldWord U m k f‖ ≤ ‖vacuum U t‖ *
      ∏ i, (Real.sqrt t⁻¹ * len (f i)) := by
  have h := reference_uniform β U m f _ e ha hm (kernel_unit β U t e ha ht)
    (monotone β U ha hm hmt) (inverse_bound β U t e ha ht ht1)
  have he : vacuum U t ^ 2 = (kernel U t).det :=
    pfaffian_square _ (slot_even _) (skew_majorana β U t ha)
  rwa [← he,norm_pow,Real.sqrt_sq (norm_nonneg _)] at h

#print axioms XuGap.WardGram.reference_uniform
#print axioms XuGap.WardGram.transfer

end XuGap.WardGram
