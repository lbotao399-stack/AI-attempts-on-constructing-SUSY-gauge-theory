import JointBox.Residue

/-! Bound a weighted endpoint by the sum over the full lifted patch. An injection into the containing box preserves all distinct starting labels. -/
namespace XuGap.JointBox
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open scoped Classical
variable {L J : ℕ}

theorem inject {A B : Type} [Fintype A] [Fintype B] (f : A → B)
    (hf : Function.Injective f) (g : B → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, g (f i)) ≤ ∑ j, g j := by
  have img := Finset.sum_image (s:=Finset.univ) (f:=g) (g:=f) hf.injOn
  rw [← img]
  exact Finset.sum_le_univ_sum_of_nonneg hg

variable [NeZero L]

theorem weighted (hJ : 0 < J) (f : ActualOldNativeT0BondTag432 L J → ℝ)
    (hf : ∀ t, 0 ≤ f t) :
    (L:ℝ)^4 * (∑ t, actualOldBoxPushWeight432 (actualOldNativeT0BondDecode432 L J) t * f t)
      ≤ ∑ t, f t := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (hf t) (cap hJ t)

theorem endpoint (hJ : 0 < J) (f : ActualOldNativeT0Label432 L J → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (L:ℝ)^4 * (∑ t, actualOldBoxPushWeight432 (actualOldNativeT0BondDecode432 L J) t * f t.val)
      ≤ ∑ x, f x :=
  (weighted hJ (fun t => f t.val) (fun t => hf t.val)).trans
    (inject (fun t : ActualOldNativeT0BondTag432 L J => t.val) Subtype.val_injective f hf)

end
end XuGap.JointBox
#print axioms XuGap.JointBox.inject
#print axioms XuGap.JointBox.weighted
#print axioms XuGap.JointBox.endpoint
