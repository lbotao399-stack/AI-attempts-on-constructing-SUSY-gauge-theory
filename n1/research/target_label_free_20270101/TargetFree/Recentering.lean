import TargetFree.BlockLoss
import TargetFree.ThreeTimes

/-! Arbitrary changes of both one-point subtractions cost at most two directions.
No bound on the subtractions is assumed. -/

namespace TargetFree
open Matrix
noncomputable section

def corrected (P : Matrix Panel Panel ℂ) (l r a b : Panel → ℂ) : Matrix Panel Panel ℂ :=
  Matrix.of fun i j => P i j - a i * r j - l i * b j + a i * b j

def cross (P : Matrix Panel Panel ℂ) (l r : Panel → ℂ) : Matrix Panel Panel ℂ :=
  Matrix.of fun i j => P i j - l i * r j

def nuisance (l a : Panel → ℂ) : Matrix Panel (Fin 2) ℂ := Matrix.of fun i => ![l i,a i]

def adjustment (r b : Panel → ℂ) : Matrix (Fin 2) Panel ℂ := Matrix.of fun k j =>
  ![-b j,b j - r j] k

theorem two_terms (P : Matrix Panel Panel ℂ) (l r a b : Panel → ℂ) :
    corrected P l r a b = P + nuisance l a * adjustment r b := by
  ext i j
  simp [corrected,nuisance,adjustment,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem cross_eval (P : Matrix Panel Panel ℂ) (l r : Panel → ℂ)
    (j : GroupIndex) (v : Labels → ℂ) :
    slab (cross P l r) j *ᵥ v = slab P j *ᵥ v - (fun i => l i * ((fun k => r (j,k)) ⬝ᵥ v)) := by
  funext i
  simp only [slab,Matrix.mulVec,cross,of_apply,dotProduct,Pi.sub_apply,
    sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem a_block {P : Matrix Panel Panel ℂ} {l r a b : Panel → ℂ}
    (hu : IsUnit (corrected P l r a b)) :
    ∃ j : GroupIndex, Function.Injective (slab P j).mulVec ∧
      Function.Injective (slab (cross P l r) j).mulVec := by
  rw [two_terms] at hu
  obtain ⟨j,h⟩ := after_loss P (nuisance l a) (adjustment r b)
    (Matrix.mulVec_injective_of_isUnit hu) (by decide)
  refine ⟨j,?_,?_⟩
  · intro u v e
    apply sub_eq_zero.mp
    apply h _ 0
    rw [Matrix.mulVec_sub,e,sub_self,Matrix.mulVec_zero]
  · intro u v e
    apply sub_eq_zero.mp
    have hv : slab (cross P l r) j *ᵥ (u-v) = 0 := by rw [Matrix.mulVec_sub,e,sub_self]
    rw [cross_eval] at hv
    apply h _ ![(fun k => r (j,k)) ⬝ᵥ (u-v),0]
    rw [sub_eq_zero.mp hv]
    funext i
    simp [Matrix.mulVec,dotProduct,nuisance,Fin.sum_univ_two]

end
end TargetFree

#print axioms TargetFree.corrected
#print axioms TargetFree.cross
#print axioms TargetFree.nuisance
#print axioms TargetFree.adjustment
#print axioms TargetFree.two_terms
#print axioms TargetFree.cross_eval
#print axioms TargetFree.a_block
