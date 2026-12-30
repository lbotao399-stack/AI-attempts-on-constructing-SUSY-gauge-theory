import XuGap.TransportLabels

/-! Keeping a positive fraction of the weighted strong reserve after summing all new names. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {ι : Type*}


theorem reserve_split {E b a v c X Y : ℝ}
    (he : a + v*X ≤ E) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hc : c ≤ v/2) (hy : 0 ≤ Y) (hyx : Y ≤ X) :
    -b*E + c*b*Y ≤ -b*a - v/2*b*X := by
  have hs : c*Y ≤ v/2*X :=
    (mul_le_mul_of_nonneg_right hc hy).trans
      (mul_le_mul_of_nonneg_left hyx (by positivity))
  linarith only [mul_le_mul_of_nonneg_left he hb,mul_le_mul_of_nonneg_left hs hb]

theorem owner_payment {H A : Finset ι} {y : ι → ℝ} {b E a v c : ℝ}
    (hh : H ⊆ A) (hy : ∀ i ∈ A, 0 ≤ y i)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : c ≤ v/2)
    (he : a + v*(∑ i ∈ A, y i) ≤ E) :
    Real.exp (-b*E) * (∑ S ∈ H.powerset, ∏ i ∈ S, |coupon (c*b) y i|) ≤
      Real.exp (-b*a - v/2*b*(∑ i ∈ A, y i)) := by
  have h : ∀ i ∈ H, 0 ≤ y i := fun i hi => hy i (hh hi)
  rw [label_abs h (mul_nonneg hc hb), ← Real.exp_add, Real.exp_le_exp]
  exact reserve_split he hb (by linarith) hs (Finset.sum_nonneg h)
    (Finset.sum_le_sum_of_subset_of_nonneg hh (fun i hi _ => hy i hi))

theorem prescribed_payment {H A : Finset ι} {y : ι → ℝ} {b E a v c : ℝ}
    (hh : H ⊆ A) (hy : ∀ i ∈ A, 0 ≤ y i)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : c ≤ v/2)
    (he : a + v*(∑ i ∈ A, y i) ≤ E)
    (F : Finset (Finset ι)) (hf : F ⊆ H.powerset) :
    Real.exp (-b*E) * (∑ S ∈ F, ∏ i ∈ S, |coupon (c*b) y i|) ≤
      Real.exp (-b*a - v/2*b*(∑ i ∈ A, y i)) := by
  refine le_trans ?_ (owner_payment hh hy hb hc hs he)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Finset.sum_le_sum_of_subset_of_nonneg hf
  exact fun _ _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _)

#print axioms XuGap.LocalIndex.reserve_split
#print axioms XuGap.LocalIndex.owner_payment
#print axioms XuGap.LocalIndex.prescribed_payment

end XuGap.LocalIndex
end
