import CappedModes.Cut

/-! The threshold event needs no measurable eigenbasis. On its complement one small mode controls the massless-to-capped density ratio. -/
namespace XuGap.CappedModes
noncomputable section
open scoped BigOperators

section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open ModeProduct (weight leading product)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (r : ℝ) (hr : 0 < r) (k : ℕ)
local notation "v" => fun i => weight (ModeProduct.spectrum A i)

def clear := ∀ i, r ≤ v i

include hr in
theorem event : clear A r ↔ product A r = leading A 0 := by
  rw [ModeProduct.leading_zero,ModeProduct.product,ModeProduct.product]
  constructor
  · intro h
    exact Finset.prod_congr rfl (fun i _ => (max_eq_right (h i)).trans
      (max_eq_right (show 0 ≤ v i from Real.sqrt_nonneg _)).symm)
  · intro h i
    by_contra! d
    have w : ∏ l, ModeProduct.capped 0 (ModeProduct.spectrum A l) <
        ∏ l, ModeProduct.capped r (ModeProduct.spectrum A l) := by
      have u : 0 < ∏ l, ModeProduct.capped 0 (ModeProduct.spectrum A l) := by
        rw [← h]
        exact Finset.prod_pos fun _ _ => ModeProduct.positive r hr _
      refine Finset.prod_lt_prod ?_ ?_ ⟨i,Finset.mem_univ _,?_⟩
      · intro l hl
        by_contra! z
        exact u.ne' (Finset.prod_eq_zero hl
          (le_antisymm z (le_max_left _ _)))
      · exact fun _ _ => max_le_max_right _ hr.le
      · exact lt_of_lt_of_le (max_lt hr d) (le_max_left _ _)
    exact w.ne h.symm

theorem measurable_clear [Nonempty ι] [MeasurableSpace (Matrix ι ι ℂ)]
    [BorelSpace (Matrix ι ι ℂ)] (u : 0 < r) :
    MeasurableSet {M : Matrix ι ι ℂ | clear M r} := by
  simp only [event _ _ u,ModeProduct.leading_zero]
  exact (isClosed_eq (ModeProduct.continuous_product r) (ModeProduct.continuous_product 0)).measurableSet

end

/-! One gap event gives two complementary estimates without inverting the massless operator. The estimates still hold on the singular set. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open ModeProduct (weight leading product)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (r : ℝ) (hr : 0 < r) (k : ℕ)
local notation "v" => fun i => weight (ModeProduct.spectrum A i)
variable (θ : ℝ) (hθ : 0 < θ) (u : θ ≤ 1)

include hr hθ u in
theorem good (h : clear A (θ*r)) :
    envelope A r k * θ^k ≤ leading A 0 := by
  rw [← le_div_iff₀ (pow_pos hθ _),le_iff]
  intro j hj
  rw [le_div_iff₀ (pow_pos hθ _)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ.le u hj)
    (mul_nonneg (ModeProduct.leading_nonneg _ _) (pow_nonneg hr.le _))).trans ?_
  rw [mul_assoc,← mul_pow,mul_comm r,← (event A (θ*r) (mul_pos hθ hr)).mp h]
  exact (ModeProduct.characterization A j _).mp le_rfl _ (mul_pos hθ hr)

include hθ in
theorem bad (hk : 1 ≤ k) (h : ¬ clear A (θ*r)) :
    leading A 0 ≤ envelope A r k * θ := by
  unfold clear at h
  push Not at h
  obtain ⟨i,c⟩ := h
  have z := ModeProduct.retain A ({i} : Finset ι)
  rw [Finset.card_singleton] at z
  have b : leading A 0 = (∏ l ∈ ({i} : Finset ι)ᶜ, v l) * v i := by
    rw [ModeProduct.leading_zero,ModeProduct.product,
      ← Finset.prod_compl_mul_prod ({i} : Finset ι),Finset.prod_singleton]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl (fun _ _ =>
      max_eq_right (Real.sqrt_nonneg _))) (max_eq_right (Real.sqrt_nonneg _))
  rw [b]
  refine (mul_le_mul z c.le (Real.sqrt_nonneg _) (ModeProduct.leading_nonneg _ _)).trans ?_
  have p := slot A r k 1 hk
  rw [pow_one] at p
  rw [mul_comm θ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right p hθ.le

end

end
end XuGap.CappedModes
#print axioms XuGap.CappedModes.clear
#print axioms XuGap.CappedModes.event
#print axioms XuGap.CappedModes.measurable_clear
#print axioms XuGap.CappedModes.good
#print axioms XuGap.CappedModes.bad
