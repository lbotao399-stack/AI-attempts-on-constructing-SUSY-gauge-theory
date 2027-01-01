import Mathlib.Algebra.Group.Basic
import Mathlib.Logic.Equiv.Basic

/-! Exact finite/raw pair product coordinate equivalence for arbitrary group.
The actual physical partition supplies the J↔I⊕I⊕J0 equivalence. -/
namespace B7ActualOldDoubledHaarCoordinates
variable {I J J0 K : Type*} [Group K]

def pairProduct : (I→K)×(I→K) ≃ (I→K)×(I→K) where
  toFun u := (fun i=>u.1 i*u.2 i,u.2)
  invFun u := (fun i=>u.1 i*(u.2 i)⁻¹,u.2)
  left_inv u := by
    apply Prod.ext
    · funext i
      simp [mul_assoc]
    · rfl
  right_inv u := by
    apply Prod.ext
    · funext i
      simp [mul_assoc]
    · rfl

def readSplit (e : I ⊕ (I ⊕ J0) ≃ J) :
    (J→K) ≃ (I→K)×((I→K)×(J0→K)) where
  toFun u := (fun i=>u (e (.inl i)),fun i=>u (e (.inr (.inl i))),fun j=>u (e (.inr (.inr j))))
  invFun u j := Sum.elim u.1 (Sum.elim u.2.1 u.2.2) (e.symm j)
  left_inv u := by
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    rcases j with i|j
    · simp
    · rcases j with i|j <;> simp
  right_inv u := by
    apply Prod.ext
    · funext i
      simp
    · apply Prod.ext <;> funext i <;> simp

def productCoordinates (e : I ⊕ (I ⊕ J0) ≃ J) :
    (J→K) ≃ ((I→K)×(I→K))×(J0→K) :=
  (readSplit e).trans ((Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr pairProduct (Equiv.refl _)))

theorem coords_first (e : I ⊕ (I ⊕ J0) ≃ J) (u : J→K) (i:I) :
    (productCoordinates e u).1.1 i=u (e (.inl i))*u (e (.inr (.inl i))) := rfl
theorem coords_second (e : I ⊕ (I ⊕ J0) ≃ J) (u : J→K) (i:I) :
    (productCoordinates e u).1.2 i=u (e (.inr (.inl i))) := rfl
theorem coords_unused (e : I ⊕ (I ⊕ J0) ≃ J) (u : J→K) (j:J0) :
    (productCoordinates e u).2 j=u (e (.inr (.inr j))) := rfl

end B7ActualOldDoubledHaarCoordinates
