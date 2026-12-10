import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! R118 finite algebra for the signed physical Ward-frequency routing.  No
formalization of the Wilson measure, the transfer, or the analytic Gram
conditioning is claimed. -/
namespace D06.R118Ward
open scoped BigOperators

theorem collar_complement {A : Type*} [Ring A] (e t u : A)
    (hu : (1-e*t)*u=1) : 1-(1-e)*t*u=(1-t)*u := by
  calc
    _ = (1-e*t)*u-(1-e)*t*u := by rw [hu]
    _ = _ := by noncomm_ring

theorem collar_excluded {A : Type*} [Ring A] (e t u : A)
    (he : e*e=e) : e*((1-e)*t*u)=0 := by
  calc
    _ = (e-e*e)*t*u := by noncomm_ring
    _ = _ := by rw [he]; simp

theorem soft_complement {A : Type*} [Ring A] (b t u : A)
    (ht : b*t=b) : b*((1-t)*u)=0 := by
  calc
    _ = (b-b*t)*u := by noncomm_ring
    _ = _ := by rw [ht]; simp

theorem temporal_constant_zero {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    (f : ι → A) (c : A) (hf : ∑ i, f i=0) : (∑ i, f i*c)=0 := by
  rw [← Finset.sum_mul, hf, zero_mul]

theorem exact_two_bin {A : Type*} [CommRing A] (κ a c d : A) :
    -κ*(a-c)+(a-κ*c)+(d-a)-(d-κ*a)=0 := by ring

theorem absent_transverse_tone {A : Type*} [CommRing A] (x y z : A)
    (h : x=0 ∨ y=0 ∨ z=0) : x*y*z=0 := by
  rcases h with h|h|h <;> simp [h]

theorem dual_reproduction {A : Type*} [CommRing A] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (g : κ → ι → A)
    (b : ι → A) (y : κ → A) (q : κ)
    (hg : ∀ r, (∑ i, b i*g r i)=if q=r then 1 else 0) :
    (∑ i, b i * ∑ r, g r i*y r)=y q := by
  calc
    _ = ∑ r, ∑ i, b i*(g r i*y r) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ r, (if q=r then 1 else 0)*y r := by
      apply Finset.sum_congr rfl
      intro r hr
      calc
        _ = (∑ i, b i*g r i)*y r := by simp only [Finset.sum_mul, mul_assoc]
        _ = _ := by rw [hg]
    _ = _ := by simp

theorem jet_subtraction {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    (f g j : ι → A) (h : ∑ i, f i*j i=0) :
    (∑ i, f i*g i)=(∑ i, f i*(g i-j i)) := by
  simp only [mul_sub, Finset.sum_sub_distrib, h, sub_zero]

theorem slice_cyclic_tie {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    (a b : ι → ι → A) :
    (∑ i, ∑ j, a i j*b j i)=(∑ j, ∑ i, b j i*a i j) := by
  calc
    _ = ∑ j, ∑ i, a i j*b j i := Finset.sum_comm
    _ = _ := by simp only [mul_comm]

#print axioms collar_complement
#print axioms collar_excluded
#print axioms soft_complement
#print axioms temporal_constant_zero
#print axioms exact_two_bin
#print axioms absent_transverse_tone
#print axioms dual_reproduction
#print axioms jet_subtraction
#print axioms slice_cyclic_tie
end D06.R118Ward
