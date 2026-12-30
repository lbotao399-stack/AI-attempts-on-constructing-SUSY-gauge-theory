import Mathlib

/-! Keep the estimates of the norm and the change separate. This permits contractive column products of arbitrary length. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
variable {B C r s : ℝ} {x y : X}

structure Within {X : Type} [NormedAddCommGroup X] (B r : ℝ) (x y : X) : Prop where
  left : ‖x‖ ≤ B
  right : ‖y‖ ≤ B
  bound : ‖x-y‖ ≤ r

theorem Within.size (h : Within B r x y) : 0 ≤ B := (norm_nonneg x).trans h.left

theorem Within.radius (h : Within B r x y) : 0 ≤ r := (norm_nonneg _).trans h.bound

theorem Within.same (h : ‖x‖ ≤ B) : Within B 0 x x := ⟨h,h,by simp⟩

theorem Within.weaken (h : Within B r x y) (hc : B ≤ C) (hs : r ≤ s) :
    Within C s x y := ⟨h.left.trans hc,h.right.trans hc,h.bound.trans hs⟩

theorem Within.sum {I : Type} {f g : I → X} {M e : I → ℝ} (S : Finset I)
    (h : ∀ i ∈ S, Within (M i) (e i) (f i) (g i)) :
    Within (∑ i ∈ S, M i) (∑ i ∈ S, e i) (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  refine ⟨(norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).left),
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).right),?_⟩
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).bound)

variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ Z]
variable {A A' : X →L[ℂ] Y} {L L' : Y →L[ℂ] Z}

theorem Within.apply (h : Within C s A A') (g : Within B r x y) :
    Within (C * B) (s * B + C * r) (A x) (A' y) := by
  refine ⟨(A.le_opNorm x).trans (mul_le_mul h.left g.left (norm_nonneg _) h.size),
    (A'.le_opNorm y).trans (mul_le_mul h.right g.right (norm_nonneg _) h.size),?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub (A x) (A' x) (A' y)).trans
  rw [← ContinuousLinearMap.sub_apply,← map_sub]
  exact add_le_add
    (((A-A').le_opNorm x).trans (mul_le_mul h.bound g.left (norm_nonneg _) h.radius))
    ((A'.le_opNorm _).trans (mul_le_mul h.right g.bound (norm_nonneg _) h.size))

theorem Within.comp (h : Within C s L L') (g : Within B r A A') :
    Within (C * B) (s * B + C * r) (L.comp A) (L'.comp A') := by
  refine ⟨(L.opNorm_comp_le A).trans (mul_le_mul h.left g.left (norm_nonneg _) h.size),
    (L'.opNorm_comp_le A').trans (mul_le_mul h.right g.right (norm_nonneg _) h.size),?_⟩
  have he : L.comp A - L'.comp A' = (L-L').comp A + L'.comp (A-A') := by
    ext x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (((L-L').opNorm_comp_le A).trans (mul_le_mul h.bound g.left (norm_nonneg _) h.radius))
    ((L'.opNorm_comp_le _).trans (mul_le_mul h.right g.bound (norm_nonneg _) h.size)))

#print axioms PairedWords.Within
#print axioms PairedWords.Within.size
#print axioms PairedWords.Within.radius
#print axioms PairedWords.Within.same
#print axioms PairedWords.Within.weaken
#print axioms PairedWords.Within.sum
#print axioms PairedWords.Within.apply
#print axioms PairedWords.Within.comp

end PairedWords
end
