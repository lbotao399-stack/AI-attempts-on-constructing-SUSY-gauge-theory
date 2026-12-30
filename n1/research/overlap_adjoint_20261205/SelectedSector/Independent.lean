import XuGap.SpinPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Independent complex parameters for the two shear actions. It
suffices that restrictions to the indicated complex lines be polynomial.
The label space does not need a topology. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

open Polynomial

def OnLines (f : ℂ → ℂ → ℂ) : Prop :=
  ∀ a b : ℂ, ∃ p : ℂ[X], ∀ t : ℂ, eval t p = f (a+t*b) (conj a+t*conj b)

variable {f g : ℂ → ℂ → ℂ}

theorem fixed_lines (c : ℂ) : OnLines (fun _ _ => c) :=
  fun _ _ => ⟨C c,fun _ => eval_C⟩

theorem first_lines : OnLines (fun x _ => x) :=
  fun a b => ⟨C a + X * C b,fun _ => by simp only [eval_add,eval_C,eval_mul,eval_X]⟩

theorem last_lines : OnLines (fun _ y => y) :=
  fun a b => ⟨C (conj a) + X * C (conj b),fun _ => by simp only [eval_add,eval_C,eval_mul,eval_X]⟩

theorem OnLines.add (h : OnLines f) (k : OnLines g) :
    OnLines (fun x y => f x y + g x y) := by
  intro a b
  obtain ⟨p,hp⟩ := h a b
  obtain ⟨q,hq⟩ := k a b
  exact ⟨p+q,fun t => by rw [eval_add,hp,hq]⟩

theorem OnLines.mul (h : OnLines f) (k : OnLines g) :
    OnLines (fun x y => f x y * g x y) := by
  intro a b
  obtain ⟨p,hp⟩ := h a b
  obtain ⟨q,hq⟩ := k a b
  exact ⟨p*q,fun t => by rw [eval_mul,hp,hq]⟩

theorem OnLines.pow (h : OnLines f) (n : ℕ) :
    OnLines (fun x y => f x y ^ n) := by
  intro a b
  obtain ⟨p,hp⟩ := h a b
  exact ⟨p^n,fun t => by rw [eval_pow,hp]⟩

theorem sum_lines {ι : Type} (S : Finset ι) {w : ι → ℂ → ℂ → ℂ}
    (h : ∀ i, OnLines (w i)) : OnLines (fun x y => ∑ i ∈ S, w i x y) := by
  intro a b
  choose p hp using fun i => h i a b
  exact ⟨∑ i ∈ S, p i,fun t => by simp only [eval_finset_sum,hp]⟩

theorem OnLines.identify (h : OnLines f) (k : OnLines g) (e : ∀ z, f z (conj z) = g z (conj z))
    (x y : ℂ) : f x y = g x y := by
  let a := (x+conj y)/2
  let b := (x-conj y)/(2*Complex.I)
  obtain ⟨p,hp⟩ := h a b
  obtain ⟨q,hq⟩ := k a b
  have hz : p-q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro _ ⟨r,rfl⟩
    change eval (r:ℂ) (p-q) = 0
    rw [eval_sub,hp,hq,sub_eq_zero]
    simpa only [map_add,map_mul,Complex.conj_ofReal] using e (a+(r:ℂ)*b)
  have h₁ : a + Complex.I*b = x := by
    unfold a b
    field_simp
    ring
  have h₂ : conj a + Complex.I*conj b = y := by
    unfold a b
    simp only [map_div₀,map_add,map_sub,map_mul,map_ofNat,starRingEnd_self_apply,Complex.conj_I]
    field_simp
    ring
  have eq := (hp Complex.I).symm.trans ((congrArg (eval Complex.I) (sub_eq_zero.mp hz)).trans
    (hq Complex.I))
  rwa [h₁,h₂] at eq

#print axioms XuGap.SelectedSector.OnLines
#print axioms XuGap.SelectedSector.fixed_lines
#print axioms XuGap.SelectedSector.first_lines
#print axioms XuGap.SelectedSector.last_lines
#print axioms XuGap.SelectedSector.OnLines.add
#print axioms XuGap.SelectedSector.OnLines.mul
#print axioms XuGap.SelectedSector.OnLines.pow
#print axioms XuGap.SelectedSector.sum_lines
#print axioms XuGap.SelectedSector.OnLines.identify
end XuGap.SelectedSector
