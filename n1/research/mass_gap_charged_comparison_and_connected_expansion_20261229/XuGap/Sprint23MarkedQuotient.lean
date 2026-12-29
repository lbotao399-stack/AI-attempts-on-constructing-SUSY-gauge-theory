import XuGap.Sprint23ConnectedExclusion
import Mathlib.Analysis.Normed.Algebra.Basic

/-! Exact mark extraction, including the common empty-coefficient subtraction.
A direction may contain many distinct components with one shared square-zero label. -/
noncomputable section
namespace XuGap.Sprint23
open Finset Ring
variable {I V R : Type*} [DecidableEq V] [NormedCommRing R] [NormedAlgebra ℝ R]
variable (X : I → Finset V) (a q : I → R) (A : Finset I)

/-- Unnormalized increment of the finite partition polynomial. -/
def mark := gas X (a+q) A - gas X a A

/-- Empty, left, right and joint entries use exactly the same packing polynomial. -/
def joint (D : Finset V) : R :=
  mark X a q (free X A D) * inverse (gas X a A) -
    gas X a (free X A D) * mark X a q A * inverse (gas X a A)^2

omit [DecidableEq V] [NormedAlgebra ℝ R] in
theorem mark_annihilate {v : R} (hv : ∀ i ∈ A, v * q i = 0) :
    v * mark X a q A = 0 := by
  classical
  have prod_eq : ∀ B : Finset I, B ⊆ A → v * ∏ i ∈ B, (a+q) i = v * ∏ i ∈ B, a i := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | @insert i B hi ih =>
      intro hb
      rw [prod_insert hi, prod_insert hi, Pi.add_apply, add_mul, mul_add,
        ← mul_assoc v (q i), hv i (hb (mem_insert_self _ _)), zero_mul, add_zero,
        mul_left_comm v, ih ((subset_insert _ _).trans hb), mul_left_comm v]
  unfold mark gas
  rw [mul_sub, mul_sum, mul_sum, sub_eq_zero]
  refine sum_congr rfl fun B hb => ?_
  split
  · exact prod_eq B (mem_powerset.mp hb)
  · rfl

omit [DecidableEq V] [NormedAlgebra ℝ R] in
theorem marks_disjoint (B : Finset I) (h : ∀ i j, q i * q j = 0) :
    mark X a q A * mark X a q B = 0 := by
  apply mark_annihilate
  intro i _
  rw [mul_comm]
  exact mark_annihilate X a q A fun j _ => h i j

theorem mark_scale (h : ∀ i j, q i * q j = 0) (t : ℝ) :
    mark X a (t • q) A = t • mark X a q A := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases eq_empty_or_nonempty A with rfl | ⟨i,hi⟩
    · simp [mark, gas]
    have rec := ih (A.erase i) (erase_ssubset hi)
    have rec' := ih (free X (A.erase i) (X i))
      (Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) (erase_ssubset hi))
    let B := A.erase i
    let C := free X B (X i)
    have hm : i ∉ B := by simp [B]
    have eq : A = insert i B := (insert_erase hi).symm
    have van : q i * (gas X (a+q) C - gas X a C) = 0 :=
      mark_annihilate X a q C (fun j _ => h i j)
    have e1 : gas X (a+t • q) B = t • (gas X (a+q) B - gas X a B) + gas X a B :=
      sub_eq_iff_eq_add.mp rec
    have e2 : gas X (a+t • q) C = t • (gas X (a+q) C - gas X a C) + gas X a C :=
      sub_eq_iff_eq_add.mp rec'
    have van' : q i * gas X (a+q) C = q i * gas X a C := by
      rwa [mul_sub, sub_eq_zero] at van
    rw [eq]
    unfold mark
    simp only [gas_insert X _ hm, Pi.add_apply, Pi.smul_apply]
    change gas X (a+t • q) B + (a i+t • q i) * gas X (a+t • q) C -
        (gas X a B + a i*gas X a C) =
      t • (gas X (a+q) B + (a i+q i)*gas X (a+q) C - (gas X a B + a i*gas X a C))
    rw [e1,e2]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_sub, van',
      sub_self, smul_zero, zero_add, smul_add, smul_sub]
    abel

omit [DecidableEq V] [NormedAlgebra ℝ R] in
theorem shifted_unit {z m : R} (hz : IsUnit z) (hm : m*m = 0) :
    IsUnit (z+m) ∧ inverse (z+m) = inverse z - m * inverse z^2 := by
  have he : (z+m)*(inverse z - m*inverse z^2) = 1 := calc
    _ = z*inverse z + m*inverse z*(1-z*inverse z) - m*m*inverse z^2 := by ring
    _ = 1 := by rw [mul_inverse_cancel _ hz, hm]; ring
  have hu : IsUnit (z+m) := isUnit_iff_exists_inv.mpr ⟨_,he⟩
  exact ⟨hu, by rw [← mul_one (inverse (z+m)), inverse_mul_eq_iff_eq_mul _ _ _ hu, he]⟩

omit [DecidableEq V] [NormedAlgebra ℝ R] in
theorem gas_mark_unit (h : ∀ i j, q i * q j = 0) (ha : IsUnit (gas X a A)) :
    IsUnit (gas X (a+q) A) ∧
    inverse (gas X (a+q) A) = inverse (gas X a A) - mark X a q A * inverse (gas X a A)^2 := by
  have k := shifted_unit ha (marks_disjoint X a q A A h)
  rwa [show gas X a A + mark X a q A = gas X (a+q) A by unfold mark; abel] at k

omit [NormedAlgebra ℝ R] in
theorem joint_eq (D : Finset V) (h : ∀ i j, q i * q j = 0) (ha : IsUnit (gas X a A)) :
    avoid X (a+q) A D - avoid X a A D = joint X a q A D := by
  unfold avoid joint
  rw [(gas_mark_unit X a q A h ha).2,
    show gas X (a+q) (free X A D) = gas X a (free X A D) + mark X a q (free X A D)
      by unfold mark; abel]
  have van := marks_disjoint X a q (free X A D) A h
  rw [add_mul, mul_sub (mark _ _ _ _), ← mul_assoc (mark _ _ _ _), van]
  ring

theorem joint_scale (D : Finset V) (h : ∀ i j, q i * q j = 0) (t : ℝ) :
    joint X a (t • q) A D = t • joint X a q A D := by
  unfold joint
  rw [mark_scale X a q _ h, mark_scale X a q _ h, smul_sub, smul_mul_assoc,
    mul_smul_comm, smul_mul_assoc]

end XuGap.Sprint23
#print axioms XuGap.Sprint23.mark
#print axioms XuGap.Sprint23.joint
#print axioms XuGap.Sprint23.mark_annihilate
#print axioms XuGap.Sprint23.marks_disjoint
#print axioms XuGap.Sprint23.mark_scale
#print axioms XuGap.Sprint23.shifted_unit
#print axioms XuGap.Sprint23.gas_mark_unit
#print axioms XuGap.Sprint23.joint_eq
#print axioms XuGap.Sprint23.joint_scale
