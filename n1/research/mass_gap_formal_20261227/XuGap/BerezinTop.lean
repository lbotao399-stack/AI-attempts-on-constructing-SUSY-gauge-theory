import XuGap.PauliAlgebra
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# An ordered top Grassmann coefficient

After all sources and quadratic factors have been expanded,
a coefficient is a function of the map assigning a coordinate
to each slot. Repeated coordinates vanish. The surviving maps
are permutations, with their sign in the fixed orientation.
This yields the change-of-variables law even for singular matrices.
-/

noncomputable section
open Matrix Equiv
open scoped ComplexConjugate
namespace XuGap

variable {I : Type*} [Fintype I] [DecidableEq I]

def permutationWeight (σ : Perm I) : ℂ := ((Perm.sign σ : ℤ) : ℂ)

theorem permutationWeight_mul (σ τ : Perm I) :
    permutationWeight (σ * τ) = permutationWeight σ * permutationWeight τ := by
  simp [permutationWeight]

theorem permutationWeight_square (σ : Perm I) :
    permutationWeight σ * permutationWeight σ = 1 := by
  unfold permutationWeight
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  norm_num

theorem permutationWeight_conj (σ : Perm I) : conj (permutationWeight σ) = permutationWeight σ := by
  simp [permutationWeight]

def berezinTop (F : (I → I) → ℂ) : ℂ :=
  ∑ σ : Perm I, permutationWeight σ * F σ

def pullSlots (F : (I → I) → ℂ) (Y : CBlock I) (g : I → I) : ℂ :=
  ∑ f : I → I, F f * ∏ i, Y (f i) (g i)

theorem pullSlots_identity (F : (I → I) → ℂ) : pullSlots F 1 = F := by
  funext g
  unfold pullSlots
  rw [Finset.sum_eq_single g]
  · simp [Matrix.one_apply]
  · intro f _ hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Matrix.one_apply, if_neg hi]), mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem slots_determinant (Y : CBlock I) (f : I → I) :
    ∑ σ : Perm I, permutationWeight σ * ∏ i, Y (f i) (σ i) =
      (Y.submatrix f id).det := by
  rw [← det_transpose, det_apply']
  rfl

theorem pullSlots_sum (F : (I → I) → ℂ) (Y : CBlock I) :
    berezinTop (pullSlots F Y) = ∑ f : I → I, F f * (Y.submatrix f id).det := by
  simp only [berezinTop, pullSlots, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [← slots_determinant, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem berezinTop_pull (F : (I → I) → ℂ) (Y : CBlock I) :
    berezinTop (pullSlots F Y) = berezinTop F * Y.det := by
  have he : berezinTop F = ∑ f : I → I, F f * ((1 : CBlock I).submatrix f id).det := by
    simpa only [pullSlots_identity] using pullSlots_sum F 1
  rw [pullSlots_sum, he, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  rw [mul_assoc, ← det_mul,
    show (1 : CBlock I).submatrix f id * Y = Y.submatrix f id by
      simpa only [one_mul, submatrix_id_id] using
        (submatrix_mul (1 : CBlock I) Y f id id Function.bijective_id).symm]

theorem berezinTop_conj (F : (I → I) → ℂ) :
    conj (berezinTop F) = berezinTop (fun g => conj (F g)) := by
  simp only [berezinTop, map_sum, map_mul, permutationWeight_conj]

theorem berezinTop_continuous {X : Type*} [TopologicalSpace X]
    (F : X → (I → I) → ℂ) (h : ∀ g, Continuous (fun x => F x g)) :
    Continuous (fun x => berezinTop (F x)) :=
  continuous_finset_sum _ fun _ _ => continuous_const.mul (h _)

end XuGap

#print axioms XuGap.permutationWeight_mul
#print axioms XuGap.permutationWeight_square
#print axioms XuGap.permutationWeight_conj
#print axioms XuGap.pullSlots_identity
#print axioms XuGap.slots_determinant
#print axioms XuGap.pullSlots_sum
#print axioms XuGap.berezinTop_pull
#print axioms XuGap.berezinTop_conj
#print axioms XuGap.berezinTop_continuous
