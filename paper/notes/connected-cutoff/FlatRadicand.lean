import FlatEdge

/-! # Uniform real bounds for the flat temporal square root

The two branches use opposite signs of the Wilson numerator.
The estimate also applies when the square of the real part of the
root exceeds the real part of the radicand.
-/
namespace Paper.Reflection

theorem flat_box_pairs {a b c : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hc : 0 ≤ c) (hc' : c ≤ 2) :
    (a+b+c)/2 ≤ 1 + 2*(a*b + b*c + c*a) := by
  have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'))
    (sub_nonneg.mpr hc')
  have ht := mul_nonneg (mul_nonneg ha hb) hc
  have hs := add_nonneg (add_nonneg (mul_nonneg ha hb) (mul_nonneg hb hc)) (mul_nonneg hc ha)
  rw [← sub_nonneg]
  calc
    0 ≤ ((2-a)*(2-b)*(2-c) + a*b*c + 14*(a*b + b*c + c*a))/8 :=
      div_nonneg (add_nonneg (add_nonneg hp ht) (mul_nonneg (by norm_num) hs)) (by norm_num)
    _ = _ := by ring

theorem flat_radicand_lower {a b c t : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hc : 0 ≤ c) (hc' : c ≤ 2) (ht : t ≤ 9/8) :
    1/2 ≤ 1 + (a+b+c)^2 + ((2*a-a^2) + (2*b-b^2) + (2*c-c^2)) - 2*(a+b+c)*t := by
  have hp := sub_nonneg.mpr (flat_box_pairs ha ha' hb hb' hc hc')
  have hs := add_nonneg (add_nonneg (mul_nonneg ha hb) (mul_nonneg hb hc)) (mul_nonneg hc ha)
  have hB := add_nonneg (add_nonneg ha hb) hc
  rw [← sub_nonneg]
  calc
    0 ≤ (1 + 2*(a*b + b*c + c*a) - (a+b+c)/2)/2 +
        (a*b + b*c + c*a) + 2*(a+b+c)*(9/8-t) :=
      add_nonneg (add_nonneg (div_nonneg hp (by norm_num)) hs)
        (mul_nonneg (mul_nonneg (by norm_num) hB) (sub_nonneg.mpr ht))
    _ = _ := by ring

theorem flat_radicand_plus {a b c t R : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hc : 0 ≤ c) (hc' : c ≤ 2) (ht : t ≤ 9/8) (hR : 0 ≤ R)
    (hsq : 1 + (a+b+c)^2 + ((2*a-a^2) + (2*b-b^2) + (2*c-c^2)) -
      2*(a+b+c)*t ≤ R^2)
    (hcase : t ≤ 7/8 ∨ 3/4 ≤ a+b+c) :
    1/8 ≤ R + (a+b+c) - t := by
  rcases hcase with hl | hl
  · have hB := add_nonneg (add_nonneg ha hb) hc
    have hs := add_nonneg (add_nonneg (mul_nonneg ha hb) (mul_nonneg hb hc)) (mul_nonneg hc ha)
    have h1 : 1 ≤ R^2 := by
      refine le_trans ?_ hsq
      rw [← sub_nonneg]
      calc
        0 ≤ 2*(a*b + b*c + c*a) + 2*(a+b+c)*(1-t) :=
          add_nonneg (mul_nonneg (by norm_num) hs)
            (mul_nonneg (mul_nonneg (by norm_num) hB) (by linarith only [hl]))
        _ = _ := by ring
    have hr : 1 ≤ R := by nlinarith only [hR,h1]
    linarith only [hr,hB,hl]
  · have h1 := (flat_radicand_lower ha ha' hb hb' hc hc' ht).trans hsq
    have hr : 1/2 ≤ R := by nlinarith only [hR,h1]
    linarith only [hr,hl,ht]

theorem flat_radicand_minus {B t R : ℝ} (hR : 0 ≤ R)
    (hB : B ≤ 3/4) (ht : 7/8 ≤ t) : 1/8 ≤ R + t - B := by
  linarith only [hR,hB,ht]

theorem flat_radicand {a b c t : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hc : 0 ≤ c) (hc' : c ≤ 2) (ht : t ≤ 9/8) :
    let B := a+b+c
    let S := (2*a-a^2) + (2*b-b^2) + (2*c-c^2)
    let A := 1+B^2+S-2*B*t
    1/2 ≤ A ∧ ∀ R : ℝ, 0 ≤ R → A ≤ R^2 →
      ((t ≤ 7/8 ∨ 3/4 ≤ B) → 1/8 ≤ R+B-t) ∧
      (B ≤ 3/4 → 7/8 ≤ t → 1/8 ≤ R+t-B) := by
  intro B S A
  refine ⟨flat_radicand_lower ha ha' hb hb' hc hc' ht, fun R hR hsq => ?_⟩
  exact ⟨flat_radicand_plus ha ha' hb hb' hc hc' ht hR hsq, flat_radicand_minus hR⟩

end Paper.Reflection
