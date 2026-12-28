import XuGap.TopOrientation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Nonvanishing of the ordered polynomial exactly off the singular locus

A vanishing vacuum would propagate through all even degrees by the
equation contact, contradicting the top word in the given orientation.
-/

variable {N : ℕ} [NeZero N] (A : Kernel N)

theorem vanish_next (s : Skew A) (h : IsUnit A) (k : ℕ)
    (hv : ∀ f, orderedWord N k A f = 0) (g : Rows N (k+2)) :
    orderedWord N (k+2) A g = 0 := by
  obtain ⟨f,u,v,rfl⟩ := append_split g
  obtain ⟨z,e⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr h v
  change z ᵥ* A = v at e
  rw [← e,contact_all A f s]
  simp [hv]

theorem vanish_all_even (s : Skew A) (h : IsUnit A) (hp : pfaffianOrdered N A = 0)
    (k : ℕ) (even : Even k) : ∀ f, orderedWord N k A f = 0 := by
  obtain ⟨j,rfl⟩ := even
  induction j with
  | zero =>
    intro f
    have e : f = (fun j : Fin 0 => (Fin.elim0 j : Row N)) := by
      funext j
      exact Fin.elim0 j
    rw [e]
    exact hp
  | succ j ih =>
    rw [show j.succ+j.succ = (j+j)+2 by omega]
    exact vanish_next A s h _ ih

theorem pfaffian_ne (even : Even N) (s : Skew A) (h : IsUnit A) :
    pfaffianOrdered N A ≠ 0 := by
  intro hp
  have e := vanish_all_even A s h hp N even (fun j => basisRow ((1 : SlotPerm N) j))
  rw [top_word,orientation_one] at e
  exact one_ne_zero e

theorem pfaffian_ne_iff (even : Even N) (s : Skew A) :
    pfaffianOrdered N A ≠ 0 ↔ IsUnit A :=
  ⟨pfaffian_invertible A s,pfaffian_ne A even s⟩

theorem pfaffian_zero_iff (even : Even N) (s : Skew A) :
    pfaffianOrdered N A = 0 ↔ A.det = 0 := by
  rw [← not_iff_not]
  change pfaffianOrdered N A ≠ 0 ↔ A.det ≠ 0
  rw [pfaffian_ne_iff A even s,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

#print axioms XuGap.OriginalMeasure.vanish_next
#print axioms XuGap.OriginalMeasure.vanish_all_even
#print axioms XuGap.OriginalMeasure.pfaffian_ne
#print axioms XuGap.OriginalMeasure.pfaffian_ne_iff
#print axioms XuGap.OriginalMeasure.pfaffian_zero_iff

end XuGap.OriginalMeasure
