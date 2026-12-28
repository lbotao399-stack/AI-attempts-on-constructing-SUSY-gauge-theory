import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Push

/-!
# Cancellation in a finite polarization sum

A term missing one of the tensor slots cancels under the sign flip
in just that slot. A permutation has constant character one.
-/
noncomputable section
open Finset Function
namespace XuGap
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200

variable {m : ℕ} {V Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

def Compose.slotSign (b : Bool) : ℂ := if b then -1 else 1

open Compose

def Compose.signProduct (u : Fin m → Bool) : ℂ := ∏ i, slotSign (u i)

def Compose.signCharacter (f : Fin m → Fin m) (u : Fin m → Bool) : ℂ :=
  signProduct u * signProduct (u ∘ f)

theorem Compose.sign_flip (u : Fin m → Bool) (a : Fin m) :
    signProduct (update u a (!u a)) = -signProduct u := by
  unfold signProduct
  rw [← mul_prod_erase univ _ (mem_univ a),← mul_prod_erase univ (fun i => slotSign (u i)) (mem_univ a),
    update_self,show slotSign (!u a) = -slotSign (u a) by cases u a <;> simp [slotSign],neg_mul]
  congr 2
  exact prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]

theorem Compose.sign_cancel (f : Fin m → Fin m) (h : ¬ Surjective f) :
    ∑ u, signCharacter f u = 0 := by
  unfold Surjective at h
  push_neg at h
  obtain ⟨a,ha⟩ := h
  let flip := fun u : Fin m → Bool => update u a (!u a)
  have inv : Involutive flip := by
    intro u
    simp [flip,update_idem]
  have refl (u : Fin m → Bool) : signCharacter f (flip u) = -signCharacter f u := by
    have same : flip u ∘ f = u ∘ f := funext fun i => update_of_ne (ha i) _ _
    rw [signCharacter,signCharacter,same,show signProduct (flip u) = -signProduct u from sign_flip u a,neg_mul]
  have eq : (∑ u, signCharacter f (flip u)) = ∑ u, signCharacter f u :=
    Equiv.sum_comp (inv.toPerm flip) (signCharacter f)
  simp only [refl,sum_neg_distrib] at eq
  have z : (2:ℂ) * (∑ u, signCharacter f u) = 0 := by
    rw [two_mul,← neg_eq_iff_add_eq_zero]
    exact eq
  exact (mul_eq_zero.mp z).resolve_left two_ne_zero

theorem Compose.sign_perm (f : Fin m → Fin m) (h : Surjective f) (u : Fin m → Bool) :
    signCharacter f u = 1 := by
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨h,rfl⟩)
  have eq : signProduct (u ∘ f) = signProduct u := e.prod_comp (fun i => slotSign (u i))
  rw [signCharacter,eq,signProduct,← prod_mul_distrib]
  exact prod_eq_one fun i _ => by cases u i <;> simp [slotSign]

#print axioms XuGap.Compose.sign_flip
#print axioms XuGap.Compose.sign_cancel
#print axioms XuGap.Compose.sign_perm
end XuGap
