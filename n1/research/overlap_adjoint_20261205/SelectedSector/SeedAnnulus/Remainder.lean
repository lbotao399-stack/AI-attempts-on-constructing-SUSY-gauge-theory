import SeedAnnulus.BySite

/-! Subtract the original preweighted affine scalar. The common carry cancels before applying the second-order error bound. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

variable {x y v w t L : ℝ}

theorem remainder (hw : 0 ≤ w) (ht : 0 ≤ t) (hu : t ≤ 1) (hl : 0 ≤ L)
    (hx : |x-v| ≤ L*t) (he : |y-x| ≤ L*t^2) :
    (Real.sqrt w*(y-v))^2/2 ≤ w*((x-v)^2/2) + w*(2*L^2*t^3) := by
  have h₁ := mul_le_mul he hx (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h₂
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ L^2*t^3 by positivity)
  have h₄ : (y-v)^2/2 ≤ (x-v)^2/2+2*L^2*t^3 := by
    linarith only [(le_abs_self _).trans h₁,h₂,h₃,show 0 ≤ L^2*t^3 by positivity]
  rw [mul_pow,Real.sq_sqrt hw,mul_div_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left h₄ hw

variable {I A : Type} (roster : Finset I) (cho : Finset A)
    (f : A → I) (h : Set.InjOn f cho) (q : ∀ i ∈ cho, f i ∈ roster)

include h q in
theorem partial_sum (g : I → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ a ∈ cho, g (f a)) ≤ ∑ i ∈ roster, g i := by
  classical
  rw [← Finset.sum_image h]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hg i)
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  exact q a ha

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.remainder
#print axioms XuGap.SeedAnnulus.partial_sum
