import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fin.Basic

/-! Arbitrary-order tensor-index symmetry from the two-component Weyl
divergence, with no upper bound on derivative order. The exact differential
row certificate is FreeWeylPDERowsLite; actual smooth-jet registration separate. -/
namespace WeylJetSymmetryLite
open Function Equiv

variable {α β T : Type*} [DecidableEq α]

def setTwo (x : α → Fin 2) (i j : α) (a b : Fin 2) : α → Fin 2 :=
  Function.update (Function.update x i a) j b

def SwapInv (J : (α → Fin 2) → T) (i j : α) : Prop :=
  ∀ x, J (x ∘ Equiv.swap i j) = J x

theorem setTwo_same (x : α → Fin 2) (i j : α) : setTwo x i j (x i) (x j)=x := by
  simp [setTwo]

theorem swap_setTwo (x : α → Fin 2) {i j : α} (hij : i≠j) :
    x ∘ Equiv.swap i j = setTwo x i j (x j) (x i) := by
  funext k
  by_cases hi : k=i
  · subst k; simp [setTwo,hij]
  by_cases hj : k=j
  · subst k; simp [setTwo]
  simp [setTwo,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

/-- In dimension two ε-contraction zero means entry01=entry10.
This detects exactly the antisymmetric part of any two tensor slots. -/
theorem swap_of_contraction (J : (α → Fin 2) → T) {i j : α} (hij : i≠j)
    (h : ∀ x, J (setTwo x i j 0 1) = J (setTwo x i j 1 0)) : SwapInv J i j := by
  intro x
  have q : ∀ (a : Fin 2), a=0 ∨ a=1 := by decide
  rw [swap_setTwo x hij]
  calc
    J (setTwo x i j (x j) (x i)) = J (setTwo x i j (x i) (x j)) := by
      rcases q (x i) with hi|hi <;> rcases q (x j) with hj|hj
      · rw [hi,hj]
      · rw [hi,hj]; exact (h x).symm
      · rw [hi,hj]; exact h x
      · rw [hi,hj]
    _ = J x := by rw [setTwo_same]

theorem star_swaps (J : (α → Fin 2) → T) (f : α) (h : ∀ i, SwapInv J i f) :
    ∀ i j, SwapInv J i j := by
  intro i j x
  by_cases e : i=j
  · subst j; simp
  by_cases a : i=f
  · subst i
    rw [Equiv.swap_comm]
    exact h j x
  by_cases b : j=f
  · subst j; exact h i x
  have q := Equiv.swap_mul_swap_mul_swap (x:=i) (y:=f) (z:=j) a e
  rw [Equiv.swap_comm f j,Equiv.swap_comm j i] at q
  have t (k : α) : (Equiv.swap i j) k = Equiv.swap j f (Equiv.swap i f (Equiv.swap j f k)) := by
    rw [←q]; rfl
  have u : x ∘ Equiv.swap i j = ((x ∘ Equiv.swap j f) ∘ Equiv.swap i f) ∘ Equiv.swap j f := by
    funext k; exact congrArg x (t k)
  rw [u,h j,h i,h j]

/-- All undotted permutation invariance from the field-index star of swaps. -/
theorem sym_of_star [Finite α] (J : (α → Fin 2) → T) (f : α) (h : ∀ i, SwapInv J i f)
    (σ : Equiv.Perm α) : ∀ x, J (x ∘ σ) = J x := by
  have p := star_swaps J f h
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro x; rfl
  | swap_mul σ i j hij ih =>
    intro x
    change J ((x ∘ Equiv.swap i j) ∘ σ) = J x
    rw [ih,p i j]

/-- Commuting derivative pairs gives a simultaneous left and right swap.
After left symmetry the right swap is independently available. -/
theorem right_sym_of_pairs [Finite β] [DecidableEq β] (J : (α → Fin 2) → (β → Fin 2) → T)
    (d : β → α) (hl : ∀ y i j, SwapInv (fun x => J x y) i j)
    (hp : ∀ (i j : β) x y, J (x ∘ Equiv.swap (d i) (d j)) (y ∘ Equiv.swap i j) = J x y)
    (τ : Equiv.Perm β) : ∀ x y, J x (y ∘ τ) = J x y := by
  have r (i j : β) (x : α → Fin 2) (y : β → Fin 2) : J x (y ∘ Equiv.swap i j)=J x y := by
    exact (hl (y ∘ Equiv.swap i j) (d i) (d j) x).symm.trans (hp i j x y)
  induction τ using Equiv.Perm.swap_induction_on with
  | one => intro x y; rfl
  | swap_mul τ i j hij ih =>
    intro x y
    change J x ((y ∘ Equiv.swap i j) ∘ τ)=J x y
    rw [ih,r]

#print axioms WeylJetSymmetryLite.swap_of_contraction
#print axioms WeylJetSymmetryLite.star_swaps
#print axioms WeylJetSymmetryLite.sym_of_star
#print axioms WeylJetSymmetryLite.right_sym_of_pairs
end WeylJetSymmetryLite
