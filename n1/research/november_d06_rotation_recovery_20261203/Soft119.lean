import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! R119 finite identities for actual-clock summation by parts, a smooth
(non-idempotent) collar, and the Fourier low/high leakage argument.
These statements do not formalize the underlying Wilson transfer or its Gibbs law. -/
namespace D06.R119Soft
open scoped BigOperators

theorem smooth_reproducer {A : Type*} [Ring A] (e t u : A)
    (hv : (1-e*t)*u=1) : 1-(1-e)*t*u=(1-t)*u := by
  calc
    _ = (1-e*t)*u-(1-e)*t*u := by rw [hv]
    _ = _ := by noncomm_ring

theorem intertwine {A : Type*} [Ring A] (e t : A) :
    (1-t*e)*t=t*(1-e*t) := by noncomm_ring

theorem bounded_band_complement {A : Type*} [Ring A] (b t u : A)
    (hb : b*t=b) : b*((1-t)*u)=0 := by
  calc
    _ = (b-b*t)*u := by noncomm_ring
    _ = 0 := by rw [hb]; simp

theorem smooth_core_zero {A : Type*} [Ring A] (core e t u : A)
    (hc : core*e=core) : core*((1-e)*t*u)=0 := by
  calc
    _ = (core-core*e)*t*u := by noncomm_ring
    _ = 0 := by rw [hc]; simp

theorem low_leak {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (L H eps : K) (hed : 0≤eps)
    (hH : H≤2) (hs : L≤L/2+eps*H) : L≤4*eps := by
  have hh := mul_le_mul_of_nonneg_left hH hed
  linarith

theorem dual_clock {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (L H eps : K) (he : 0≤eps)
    (hL : L≤4*eps) (hH : H≤2) : L+H*eps≤6*eps := by
  have hh := mul_le_mul_of_nonneg_right hH he
  linarith

theorem periodic_sbp {R ι : Type*} [CommRing R] [Fintype ι]
    (e : ι ≃ ι) (χ f : ι → R) (c : R) (hχ : ∀ i, χ (e i)=c*χ i) :
    (∑ i, χ i*(f i-c*f (e i)))=0 := by
  have h : (∑ i, χ (e i)*f (e i))=∑ i, χ i*f i :=
    e.sum_comp (fun i => χ i*f i)
  simp only [hχ, mul_assoc, mul_left_comm c] at h
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← h, sub_self]

theorem iter_sbp {R : Type*} [CommRing R] (F : ℕ → R) (k : R)
    (h : ∀ n, F (n+1)=k*F n) (n : ℕ) : F n=k^n*F 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [h n, ih, pow_succ]; ring

theorem actual_slab_split {R : Type*} [CommRing R] (x y z w : R) :
    1-x*y*z*w=(1-x)+x*(1-y)+x*y*(1-z)+x*y*z*(1-w) := by ring

#print axioms smooth_reproducer
#print axioms intertwine
#print axioms bounded_band_complement
#print axioms smooth_core_zero
#print axioms low_leak
#print axioms dual_clock
#print axioms periodic_sbp
#print axioms iter_sbp
#print axioms actual_slab_split
end D06.R119Soft
