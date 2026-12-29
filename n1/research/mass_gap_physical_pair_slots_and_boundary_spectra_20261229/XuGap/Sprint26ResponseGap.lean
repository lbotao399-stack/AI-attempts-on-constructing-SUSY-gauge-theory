import XuGap.Sprint26TrialRead

/-!
# A quantitative opposite gap from the two trial readings

Only a trial floor, a trial ceiling and a high test are needed. The scalar
condition is the smaller-root bound for a two by two triangular matrix,
written without subtraction of nearly equal radicals.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {B P F : Submodule ℂ E} {c η σ g : ℝ}

/-- Scalar elimination with the orthogonal part of the response retained. -/
theorem triangular_gap {u v b z q r : ℝ}
    (hc : 0 < c) (hg : 0 ≤ g) (lt : g < c) (hs : 0 ≤ σ)
    (price : g^2 * (c^2 + η^2 - g^2) ≤ c^2 * σ^2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : v ≤ b)
    (a : c * u ≤ z + r) (low : σ * b ≤ q) (high : q^2 + r^2 ≤ (η*b)^2) :
    g^2 * (u^2 + v^2) ≤ q^2 + z^2 := by
  have cp : 0 < c^2 - g^2 := sub_pos.mpr ((sq_lt_sq₀ hg hc.le).mpr lt)
  have a2 := pow_le_pow_left₀ (mul_nonneg hc.le hu) a 2
  have l2 := pow_le_pow_left₀ (mul_nonneg hs (hv.trans hb)) low 2
  have v2 := pow_le_pow_left₀ hv hb 2
  have x : (c^2-g^2) * (g^2*u^2 - z^2) ≤ g^2*r^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
    have h := mul_le_mul_of_nonneg_left a2 (mul_nonneg (sq_nonneg g) cp.le)
    have k := sq_nonneg ((c^2-g^2)*z - g^2*r)
    ring_nf at h k ⊢
    linarith only [h, k]
  have y : g^2*r^2 ≤ (c^2-g^2) * (q^2 - g^2*v^2) := by
    have a' := mul_le_mul_of_nonneg_left high (sq_nonneg g)
    have b' := mul_le_mul_of_nonneg_left l2 (sq_nonneg c)
    have p := mul_le_mul_of_nonneg_right price (sq_nonneg b)
    have e := mul_le_mul_of_nonneg_left v2 (mul_nonneg cp.le (sq_nonneg g))
    ring_nf at a' b' p e ⊢
    linarith only [a', b', p, e]
  have h := le_of_mul_le_mul_left (x.trans y) cp
  linarith only [h]

theorem pr_contract (A : Submodule ℂ E) (x : E) : ‖pr A x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    linarith only [pr_sq A x, sq_nonneg ‖pr Aᗮ x‖])

/-- The blocked response floor is measured on the original trial vectors.
In particular no chosen basis in the moving six-space occurs. -/
theorem response_occupied_gap (minus : B ≤ Pᗮ) (hc : 0 < c) (hc1 : c ≤ 1)
    (high : ∀ w ∈ Bᗮ ⊓ Pᗮ, c * ‖w‖ ≤ ‖pr Fᗮ w‖)
    (low : ∀ b ∈ B, ‖pr Fᗮ b‖ ≤ η * ‖b‖)
    (read : ∀ b ∈ B, σ * ‖b‖ ≤ ‖pr (receiver P F B) (pr F b)‖)
    (hg : 0 ≤ g) (lt : g < c) (hs : 0 ≤ σ)
    (price : g^2 * (c^2 + η^2 - g^2) ≤ c^2 * σ^2) :
    ∀ x ∈ F, g * ‖x‖ ≤ ‖pr P x‖ := by
  intro x hx
  let K := receiver P F B
  have sub : K ≤ P := inf_le_right
  obtain ⟨v, ⟨b, hb, rfl⟩, u, hu, rfl⟩ := mem_sup.mp ((trial_split B F).ge hx)
  have q : pr K (pr P (pr F b + u)) = pr K (pr F b) := by
    rw [pr_nested sub, map_add, pr_zero.mpr
      (show u ∈ Kᗮ from orthogonal_le (show K ≤ (F ⊓ Bᗮ)ᗮ from inf_le_left)
        ((F ⊓ Bᗮ).le_orthogonal_orthogonal hu)), add_zero]
  have a : c * ‖u‖ ≤ ‖pr Kᗮ (pr P (pr F b + u))‖ + ‖pr Kᗮ (pr P (pr F b))‖ := by
    have e : pr Kᗮ (pr P (pr F b + u)) - pr Kᗮ (pr P (pr F b)) = pr P u := by
      rw [pr_other, pr_other K (pr P (pr F b)), q, pr_nested sub, sub_sub_sub_cancel_right,
        map_add, add_sub_cancel_left]
    have t := regular_floor minus hc hc1 high u hu
    rw [← e] at t
    exact t.trans (norm_sub_le _ _)
  have l : σ * ‖b‖ ≤ ‖pr K (pr P (pr F b + u))‖ := by rw [q]; exact read b hb
  have h : ‖pr K (pr P (pr F b + u))‖^2 + ‖pr Kᗮ (pr P (pr F b))‖^2 ≤ (η * ‖b‖)^2 := by
    rw [q, ← pr_nested sub (pr F b), ← pr_sq]
    have e := pr_contract P (pr Fᗮ b)
    rw [pr_other F, map_sub, pr_zero.mpr (minus hb), zero_sub, norm_neg, ← pr_other F] at e
    exact pow_le_pow_left₀ (norm_nonneg _) (e.trans (low b hb)) 2
  have orth : u ∈ (B.map (pr F))ᗮ := by
    have e : u ∈ (B.map (pr F))ᗮ ⊓ F := by rw [read_missing]; exact ⟨hu.2, hu.1⟩
    exact e.1
  apply (sq_le_sq₀ (mul_nonneg hg (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, orthogonal_sum_sq (B.map (pr F)) (show pr F b ∈ B.map (pr F) from
    ⟨b,hb,rfl⟩) orth, add_comm (‖pr F b‖^2), pr_sq K (pr P (pr F b + u))]
  exact triangular_gap hc hg lt hs price (norm_nonneg _) (norm_nonneg _) (pr_contract F b) a l h

theorem response_opposite_gap (minus : B ≤ Pᗮ) (hc : 0 < c) (hc1 : c ≤ 1)
    (high : ∀ w ∈ Bᗮ ⊓ Pᗮ, c * ‖w‖ ≤ ‖pr Fᗮ w‖)
    (low : ∀ b ∈ B, ‖pr Fᗮ b‖ ≤ η * ‖b‖)
    (read : ∀ b ∈ B, σ * ‖b‖ ≤ ‖pr (receiver P F B) (pr F b)‖)
    (hg : 0 ≤ g) (lt : g < c) (hs : 0 ≤ σ)
    (price : g^2 * (c^2 + η^2 - g^2) ≤ c^2 * σ^2) :
    ∀ w ∈ Pᗮ, g * ‖w‖ ≤ ‖pr Fᗮ w‖ := by
  have m := response_occupied_gap minus hc hc1 high low read hg lt hs price
  have z : 0 ≤ 1-g^2 := by nlinarith
  have cs : g^2 + Real.sqrt (1-g^2)^2 = 1 := by rw [Real.sq_sqrt z]; ring
  have ht := Real.sqrt_nonneg (1-g^2)
  have h : ∀ x ∈ F, ‖pr Pᗮ x‖ ≤ Real.sqrt (1-g^2) * ‖x‖ := by
    intro x hx
    apply floor_to_ceiling Pᗮ ht cs _ hg
    simpa only [orthogonal_orthogonal] using m x hx
  exact fun w hw => ceiling_to_floor F hg cs (reverse_ceiling ht h w hw)

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.triangular_gap
#print axioms XuGap.Sprint26.pr_contract
#print axioms XuGap.Sprint26.response_occupied_gap
#print axioms XuGap.Sprint26.response_opposite_gap
