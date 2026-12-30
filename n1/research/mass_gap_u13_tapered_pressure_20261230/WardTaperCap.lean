import XuGap.WardTaperReciprocal

/-!
# Sharp cap on the unpaired determinant, without coefficient positivity
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {O : Matrix I I ℂ} {a b r : I → ℝ}

theorem amplitude_ratio (ho : circle O) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
    amplitude b O ≤ Real.sqrt (∏ i, b i / a i) * amplitude a O := by
  have hb : ∀ i, 0 < b i := fun i => (ha i).trans_le (hab i)
  have hx : amplitude b⁻¹ (1-O) ≤ amplitude a⁻¹ (1-O) :=
    amplitude_mono (circle_other ho) (fun i => (inv_pos.mpr (hb i)).le)
      (fun i => inv_anti₀ (ha i) (hab i))
  rw [reciprocal hb,reciprocal ha,Finset.prod_div_distrib,
    Real.sqrt_div (Finset.prod_nonneg (fun i _ => (hb i).le)),← mul_assoc,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr (Finset.prod_pos fun i _ => ha i)).ne']
  exact mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)

theorem amplitude_ratio_bound (ho : circle O) (ha : ∀ i, 0 < a i)
    (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ r i * a i) :
    amplitude b O ≤ Real.sqrt (∏ i, r i) * amplitude a O := by
  apply (amplitude_ratio ho ha hab).trans
  apply mul_le_mul_of_nonneg_right _ (amplitude_nn _ _)
  exact Real.sqrt_le_sqrt (Finset.prod_le_prod
    (fun i _ => div_nonneg ((ha i).le.trans (hab i)) (ha i).le)
    (fun i _ => (div_le_iff₀ (ha i)).mpr (hb i)))

open Filter Topology in
theorem amplitude_cap (ho : circle O) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hr : ∀ i, 1 ≤ r i) (hb : ∀ i, b i ≤ r i * a i) :
    amplitude b O ≤ Real.sqrt (∏ i, r i) * amplitude a O := by
  have he (x : I → ℝ) : Tendsto (fun t : ℝ => amplitude (fun i => x i+t) O) (𝓝[>] 0)
      (𝓝 (amplitude x O)) := by
    simpa only [ContinuousWithinAt,add_zero] using
      (amplitude_cont x O).continuousWithinAt (s := Set.Ioi 0) (x := 0)
  apply le_of_tendsto_of_tendsto (he b) (tendsto_const_nhds.mul (he a))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  refine amplitude_ratio_bound ho (fun i => add_pos_of_nonneg_of_pos (ha i) ht)
    (fun i => add_le_add_right (hab i) t) (fun i => ?_)
  rw [mul_add]
  exact add_le_add (hb i) (le_mul_of_one_le_left ht.le (hr i))

#print axioms XuGap.WardTaper.amplitude_ratio
#print axioms XuGap.WardTaper.amplitude_ratio_bound
#print axioms XuGap.WardTaper.amplitude_cap

end XuGap.WardTaper
