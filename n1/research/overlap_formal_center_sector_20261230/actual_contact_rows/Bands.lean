import Normal

/-! Algebraic boundary of D11 F (20) and (21). A caller that labels
ordinary complementary products supplies the grouped sums. No spectral
or probabilistic hypothesis is inferred from a finite check. -/
set_option autoImplicit false
noncomputable section
open Finset Actual1655
open scoped Matrix
namespace Contact1655

variable {I T : Type} [Fintype I]

omit [Fintype I] in
theorem alt_sum (w : Row I → ℂ) (os : Rows I) (B : Finset T)
    (g : T → Rows I → ℂ) :
    alt w os (fun t => ∑ b ∈ B, g b t) = ∑ b ∈ B, alt w os (g b) := by
  induction os generalizing g with
  | nil => simp [alt]
  | cons o os ih =>
    simp only [alt]
    rw [ih (fun b t => g b (o::t)),Finset.mul_sum,Finset.sum_sub_distrib]

theorem pair_sum (xs os : Rows I) (B : Finset T) (g : T → Rows I → ℂ) :
    pair xs os (fun t => ∑ b ∈ B, g b t) = ∑ b ∈ B, pair xs os (g b) := by
  induction xs generalizing os with
  | nil => rfl
  | cons x xs ih =>
    simp only [pair] at ih ⊢
    simp only [mixed,ih]
    rw [alt_sum _ _ B (fun b t => mixed prod xs t (g b)),Finset.sum_neg_distrib]

def grouped (es os : Rows I) (f : Rows I → ℂ) :=
  (-1:ℂ)^((es.length + os.length).choose 2) * pair es.reverse os f

/-- One tag is the multiset of **selected** ordinary singular values.
The input finite set enumerates whole grouped coefficients, with no
extra multiplicity. Empty lists and all-zero multisets are low. -/
def low (w : ℝ) (b : Multiset ℝ) := ∀ s ∈ b, s ≤ w

theorem retain_kernel (w : ℝ) (hw : 0 ≤ w) (b : Multiset ℝ)
    (h : ∀ s ∈ b, s = 0) : low w b := by
  intro s hs
  rw [h s hs]
  exact hw

/-- Pass through the entire mixed exponential without assigning any new
spectral label to a mixed contact. Each list is filtered as a whole. -/
theorem split_lists [LinearOrder I] (A : Mat I) (sk : Aᵀ = -A) (es os : Rows I)
    (B : Finset (Multiset ℝ)) (w : ℝ) [DecidablePred (low w)]
    (g : Multiset ℝ → Rows I → ℂ)
    (h : ∀ rs, ordinary A rs = ∑ b ∈ B, g b rs) :
    source A es os - grouped es os (fun rs => ∑ b ∈ B.filter (low w), g b rs) =
      ∑ b ∈ B.filter (fun b => ¬low w b), grouped es os (g b) := by
  rw [identity16 A sk,show ordinary A = _ from funext h]
  unfold grouped
  rw [pair_sum,pair_sum,← mul_sub,← Finset.mul_sum]
  congr 1
  exact sub_eq_of_eq_add' (Finset.sum_filter_add_sum_filter_not B (low w)
    (fun b => pair es.reverse os (g b))).symm

/-- Pointwise version of the high-column step after (21). The supplied
nonnegative u is squared row weight per singular direction, before dilation.
No inverse is taken at or below w. -/
theorem high_column (B : Finset T) (σ u : T → ℝ) (a w t P Q : ℝ)
    (ha : 0 ≤ a) (hw : 0 < w) (ht : 0 < t)
    (hu : ∀ i ∈ B, 0 ≤ u i)
    (projection : (∑ i ∈ B, if σ i ≤ t then u i else 0) ≤ P)
    (total : (∑ i ∈ B, u i) ≤ Q) :
    (∑ i ∈ B, if w < σ i then a / σ i * u i else 0) ≤
      a / w * P + a / t * Q := by
  have aw := div_nonneg ha hw.le
  have at' := div_nonneg ha ht.le
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left projection aw)
    (mul_le_mul_of_nonneg_left total at'))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hu' := hu i hi
  have right := mul_nonneg at' hu'
  by_cases e : w < σ i
  · rw [if_pos e]
    by_cases s : σ i ≤ t
    · rw [if_pos s]
      exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ha hw e.le) hu') right
    · rw [if_neg s,mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left ha ht (le_of_not_ge s)) hu'
  · rw [if_neg e]
    apply add_nonneg _ right
    apply mul_nonneg aw
    split
    · exact hu'
    · exact le_rfl

end Contact1655
