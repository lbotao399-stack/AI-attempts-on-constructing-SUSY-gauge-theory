import XuGap.Sprint23RootedPolarization
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt

/-! Realize a fresh label by the sum norm on R[ε]/(ε²).
The second occurrence has arbitrary coefficients in R. -/
noncomputable section
namespace XuGap.Sprint23
open Finset Ring TrivSqZeroExt
variable {I V R : Type*} [DecidableEq V] [NormedCommRing R]
variable (X : I → Finset V) (a q : I → R) (A : Finset I)

def constantPart (a : I → R) : I → TrivSqZeroExt R R := fun i => inl (a i)
def linearPart (q : I → R) : I → TrivSqZeroExt R R := fun i => inr (q i)

/-- Coefficient of ε in the original polynomial, before regular division. -/
def insertion : R := (gas X (constantPart a + linearPart q) A).snd

def covariance (D : Finset V) : R :=
  insertion X a q (free X A D) * inverse (gas X a A) -
    gas X a (free X A D) * insertion X a q A * inverse (gas X a A)^2

omit [DecidableEq V] in
theorem gas_constant : gas X (constantPart a) A = inl (gas X a A) := by
  classical
  change _ = inlHom R R (gas X a A)
  unfold gas
  rw [map_sum]
  refine sum_congr rfl fun B _ => ?_
  split
  · rw [map_prod]; rfl
  · exact (map_zero _).symm

omit [DecidableEq V] in
theorem mark_linear : mark X (constantPart a) (linearPart q) A = inr (insertion X a q A) := by
  classical
  have h : (gas X (constantPart a + linearPart q) A).fst = gas X a A := by
    change fstHom R R R (gas X (constantPart a + linearPart q) A) = _
    unfold gas
    rw [map_sum]
    refine sum_congr rfl fun B _ => ?_
    split
    · rw [map_prod]
      exact prod_congr rfl fun i _ => by
        change (inl (a i) + inr (q i) : TrivSqZeroExt R R).fst = a i
        simp
    · exact map_zero _
  unfold mark insertion
  rw [gas_constant, ← h]
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm (inr _), inl_fst_add_inr_snd_eq])

theorem insertion_insert [DecidableEq I] {B : Finset I} {i : I} (hi : i ∉ B) :
    insertion X a q (insert i B) = insertion X a q B +
      (a i * insertion X a q (free X B (X i)) + q i * gas X a (free X B (X i))) := by
  let C := free X B (X i)
  have he := sub_eq_iff_eq_add.mp (mark_linear X a q C)
  rw [gas_constant] at he
  unfold insertion
  rw [gas_insert X _ hi, he]
  simp [insertion, C, constantPart, linearPart, smul_eq_mul]

omit [DecidableEq V] in
theorem fresh_linear : fresh (linearPart q) := fun _ _ => inr_mul_inr R _ _

theorem mixed_covariance (D : Finset V) (ha : IsUnit (gas X a A)) :
    mixed X A D [linearPart q] (constantPart a) = inr (covariance X a q A D) := by
  have hi : IsUnit (gas X (constantPart a) A) := by
    rw [gas_constant]
    exact ha.map (inlHom R R)
  have he : inverse (inl (gas X a A) : TrivSqZeroExt R R) = inl (inverse (gas X a A)) := by
    rw [gas_constant] at hi
    rw [← mul_one (inverse _), inverse_mul_eq_iff_eq_mul _ _ _ hi,
      inl_mul_inl, mul_inverse_cancel _ ha, inl_one]
  simp only [mixed]
  rw [joint_eq _ _ _ _ _ (fresh_linear q) hi]
  unfold joint covariance
  rw [mark_linear,mark_linear,gas_constant,gas_constant,he,inl_pow,
    inr_mul_inl,inl_mul_inr,inr_mul_inl,inr_sub,smul_eq_mul]
  rfl

variable [NormedAlgebra ℝ R] [NormOneClass R] [CompleteSpace R]
variable {X A} {u d : ℝ}

/-- Bilinear estimate without a smallness condition on either insertion.
Apply to one roster B per root. The common gas, not the two numerators
separately, supplies the only inverse used here. -/
theorem two_insertions {J : Type*} (B : Finset J) (Y : J → Finset V) (p : J → R)
    (hu : 0 < u) (hu' : u ≤ 1) (hx : ∀ i ∈ A, (X i).Nonempty)
    (ha : ∀ x, budget X u a (hits X A x) ≤ u/16) (hd : 0 ≤ d)
    (hq : ∀ x, budget X u q (hits X A x) ≤ d) :
    (∑ j ∈ B, ‖p j * covariance X a q A (Y j)‖) ≤
      32/u * d * ∑ j ∈ B, ‖p j‖ * (1+u)^(Y j).card := by
  have ia := (regular_unit ∅ hu.le hu' hx a (fun x => (ha x).trans (by linarith))).1
  have hc (x : V) : budget X u (constantPart a) (hits X A x) ≤ u/16 := by
    simpa [budget,constantPart] using ha x
  have hl (x : V) : budget X u (linearPart q) (hits X A x) ≤ d := by
    simpa [budget,linearPart] using hq x
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h := mixed_budget (Y j) hu.le hu' hx (show 0 < u/16 by positivity)
    (fun _ : I → TrivSqZeroExt R R => d) [linearPart q]
    (by intro b hb; simp only [List.mem_singleton] at hb; subst b; exact ⟨fresh_linear q,hd,hl⟩)
    (constantPart a) (by intro x; simp only [List.length_singleton,Nat.cast_one,one_mul]
                         linarith [hc x])
  rw [mixed_covariance _ _ _ _ _ ia,norm_inr] at h
  simp only [List.length_singleton,pow_one,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,show (2:ℝ)/(u/16)=32/u by ring] at h
  rw [mul_left_comm _ ‖p j‖]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

end XuGap.Sprint23
#print axioms XuGap.Sprint23.constantPart
#print axioms XuGap.Sprint23.linearPart
#print axioms XuGap.Sprint23.insertion
#print axioms XuGap.Sprint23.covariance
#print axioms XuGap.Sprint23.gas_constant
#print axioms XuGap.Sprint23.mark_linear
#print axioms XuGap.Sprint23.insertion_insert
#print axioms XuGap.Sprint23.fresh_linear
#print axioms XuGap.Sprint23.mixed_covariance
#print axioms XuGap.Sprint23.two_insertions
