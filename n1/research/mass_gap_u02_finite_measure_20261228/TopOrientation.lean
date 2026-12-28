import XuGap.RowCombination

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The increasing Berezin orientation, and source rows on a kernel
-/

variable {N k : ℕ}

def basisRow (b : Fin N) : Row N := fun a => if b = a then 1 else 0

theorem basisRow_eval (z : Row N) (b : Fin N) : z ⬝ᵥ basisRow b = z b := by
  simp [dotProduct,basisRow]

theorem orientation_one : orientation (1 : SlotPerm N) = 1 := by simp [orientation]

theorem append_split (f : Rows N (k+2)) :
    ∃ (g : Rows N k) (u v : Row N), f = appendRows g u v := by
  refine ⟨fun j => f (Fin.castAdd 2 j), f (Fin.natAdd k (0 : Fin 2)),
    f (Fin.natAdd k (1 : Fin 2)), ?_⟩
  funext a
  refine Fin.addCases ?_ ?_ a
  · intro i
    rw [append_left]
  · intro i
    rw [append_right]
    fin_cases i <;> rfl

variable [NeZero N] (A : Kernel N)

theorem top_word (σ : SlotPerm N) :
    orderedWord N N A (fun j => basisRow (σ j)) = orientation σ := by
  rw [ordered_balance A _ (r := 0) (by omega)]
  simp only [alternate,integrand,singles,pairs,posAt_index,univ_eq_empty,prod_empty,
    factor,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
  rw [sum_eq_single σ]
  · simp [basisRow]
  · intro π _ h
    obtain ⟨j,t⟩ : ∃ i, σ i ≠ π i := by
      by_contra! e
      exact h (Equiv.ext e).symm
    have z : ∏ i, basisRow (σ i) (π i) = 0 :=
      prod_eq_zero (mem_univ j) (if_neg t)
    rw [z,mul_zero]
  · simp

theorem skew_killed (s : Skew A) (f : Rows N k) (z : Row N) (hz : z ᵥ* A = 0)
    (hne : z ≠ 0) (hk : ∀ j, z ⬝ᵥ f j = 0) : orderedWord N k A f = 0 := by
  obtain ⟨b,t⟩ : ∃ b, z b ≠ 0 := by
    by_contra! e
    exact hne (funext e)
  have d := kernel_contact A f s z hz (basisRow b)
  simp only [hk,zero_mul,sum_const_zero,basisRow_eval] at d
  exact (mul_eq_zero.mp d).resolve_left t

theorem kernel_detected (s : Skew A) (f : Rows N k) (w : orderedWord N k A f ≠ 0)
    (z : Row N) (hz : z ᵥ* A = 0) (hk : ∀ j, z ⬝ᵥ f j = 0) : z = 0 := by
  by_contra h
  exact w (skew_killed A s f z hz h hk)

theorem pfaffian_invertible (s : Skew A) (hp : pfaffianOrdered N A ≠ 0) :
    IsUnit A := by
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro u v e
  apply sub_eq_zero.mp
  apply kernel_detected A s (k := 0) (fun j => Fin.elim0 j) hp
  · rw [Matrix.sub_vecMul,sub_eq_zero]
    exact e
  · intro j
    exact Fin.elim0 j

#print axioms XuGap.OriginalMeasure.basisRow_eval
#print axioms XuGap.OriginalMeasure.orientation_one
#print axioms XuGap.OriginalMeasure.append_split
#print axioms XuGap.OriginalMeasure.top_word
#print axioms XuGap.OriginalMeasure.skew_killed
#print axioms XuGap.OriginalMeasure.kernel_detected
#print axioms XuGap.OriginalMeasure.pfaffian_invertible

end XuGap.OriginalMeasure
