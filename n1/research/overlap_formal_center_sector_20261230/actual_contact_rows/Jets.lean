import Kernel
import AllOrders
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Genuine coefficient extraction, including signed matching and all its
zero modes. No regularity or division assumption on the value at zero. -/
set_option autoImplicit false
noncomputable section
open Actual1655 Majorana1655 Finset
open scoped Matrix Polynomial
namespace Contact1655

def Jet (f : ℂ → ℂ) (d : ℂ) : Prop :=
  ∃ p : ℂ[X], (∀ m, f m = p.eval m) ∧ p.coeff 1 = d

theorem jetRule : Rule Jet where
  const a := ⟨Polynomial.C a, fun m => by simp, by simp⟩
  plus := by
    rintro f g a b ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨p+q,fun m => by simp only [hp,hq,Polynomial.eval_add],Polynomial.coeff_add ..⟩
  minus := by
    rintro f g a b ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨p-q,fun m => by simp only [hp,hq,Polynomial.eval_sub],Polynomial.coeff_sub ..⟩
  neg := by
    rintro f a ⟨p,hp,rfl⟩
    exact ⟨-p,fun m => by simp only [hp,Polynomial.eval_neg],Polynomial.coeff_neg ..⟩
  times := by
    rintro f g a b ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    refine ⟨p*q,fun m => by simp only [hp,hq,Polynomial.eval_mul],?_⟩
    rw [Polynomial.mul_coeff_one,Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_zero_eq_eval_zero,hp,hq,add_comm]
  scale := by
    rintro a f b ⟨p,hp,rfl⟩
    exact ⟨Polynomial.C a * p,fun m => by simp [hp],by simp⟩
  unique := by
    rintro f a b ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    letI : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
    rw [Polynomial.funext (p := p) (q := q) (fun z => (hp z).symm.trans (hq z))]

theorem jet_var : Jet (fun m => m) 1 :=
  ⟨Polynomial.X,fun m => by simp,by simp⟩

theorem jet_shift {f : ℂ → ℂ} {b : ℂ} (h : Jet f b) :
    Jet (fun m => m * f m) (f 0) := by
  simpa only [one_mul,zero_mul,add_zero] using jetRule.times jet_var h

theorem jet_power (i : ℕ) : Jet (fun m => powers m i) (unitAt 1 i) := by
  refine ⟨Polynomial.X ^ i,fun m => by simp [monomial],?_⟩
  simp [Polynomial.coeff_X_pow,unitAt,eq_comm]


theorem polynomialCalculus : Calculus Jet where
  toRule := jetRule
  mon := jet_power
  shift := jet_shift

/-- Polynomial coefficients of the complete contact polynomial at every
center of expansion z. -/
theorem polynomial_at {I : Type} [Fintype I] [LinearOrder I] (e : Frame I)
    (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C) (z : ℂ) (es os : Rows I) :
    Jet (fun m => source (affine A C (z+m)) es os)
      (dSource e (affine A C z) (affine A C z + (C-A)) es os) :=
  anywhere polynomialCalculus e A C a c z es os


/-- Formal power-series reading of the expanded derivative. It includes
the derivative of the moving subtraction before any mass is set to zero. -/
theorem coefficient_eq {I : Type} [Fintype I] [LinearOrder I] (e : Frame I)
    (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C) (es os : Rows I) :
    (fullP e A C es os).coeff 1 = dSource e A C es os := by
  apply jetRule.unique _ (jet_source polynomialCalculus e A C a c es os)
  exact ⟨fullP e A C es os,fun m => (fullP_eval e A C a c es os m).symm,rfl⟩

end Contact1655
