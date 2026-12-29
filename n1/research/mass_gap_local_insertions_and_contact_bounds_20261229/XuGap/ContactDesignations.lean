import Mathlib

/-!
At one polarized, signed source record, A is its actual unpaired set.
The scalar factors below multiply the coefficient with all original
incidences and signs. They act before integrating the common history.
-/
namespace XuGap.ContactDesignations
open Finset
variable {ι : Type*} [DecidableEq ι]

def restore (η : ι → ℝ) (A D : Finset ι) :=
  (∏ i ∈ D, η i) * ∏ i ∈ A \ D, (1 - η i)

omit [DecidableEq ι] in
theorem forward (η : ι → ℝ) (A : Finset ι) :
    (∑ D ∈ A.powerset, ∏ i ∈ D, -η i) = ∏ i ∈ A, (1 - η i) := by
  simp only [sub_eq_add_neg, prod_one_add]

theorem inverse (η : ι → ℝ) (A : Finset ι) :
    (∑ D ∈ A.powerset, restore η A D) = 1 := by
  unfold restore
  rw [← prod_add]
  simp

theorem inverse_at (η : ι → ℝ) (A D : Finset ι) :
    restore η A D = ∑ B ∈ (A \ D).powerset, (∏ i ∈ D, η i) * ∏ i ∈ B, -η i := by
  rw [← mul_sum, forward]; rfl

theorem missing_on_plateau (η : ι → ℝ) (A D J : Finset ι)
    (hj : J ⊆ A) (hη : ∀ i ∈ J, η i = 1) (hm : ¬ J ⊆ D) :
    restore η A D = 0 := by
  obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp hm
  have hc : (1 - η i) = 0 := sub_eq_zero.mpr (hη i hi).symm
  unfold restore
  rw [prod_eq_zero (mem_sdiff.mpr ⟨hj hi, hn⟩) hc, mul_zero]

theorem full_plateau (η : ι → ℝ) (A J : Finset ι)
    (hj : J ⊆ A) (hη : ∀ i ∈ J, η i = 1) :
    (∑ D ∈ A.powerset.filter (fun D => J ⊆ D), restore η A D) = 1 := by
  rw [← inverse η A]
  apply sum_subset (filter_subset _ _)
  intro D hd hn
  exact missing_on_plateau η A D J hj hη (fun h => hn (mem_filter.mpr ⟨hd,h⟩))

end XuGap.ContactDesignations
#print axioms XuGap.ContactDesignations.restore
#print axioms XuGap.ContactDesignations.forward
#print axioms XuGap.ContactDesignations.inverse
#print axioms XuGap.ContactDesignations.inverse_at
#print axioms XuGap.ContactDesignations.missing_on_plateau
#print axioms XuGap.ContactDesignations.full_plateau
