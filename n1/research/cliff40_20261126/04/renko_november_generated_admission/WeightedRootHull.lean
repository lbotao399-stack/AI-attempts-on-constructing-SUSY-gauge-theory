import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace WeightedRootHull

/-- N and T are independent left/right factors in an associative ring.
Embed rectangular factors in the appropriate block corners to use this
identity for the physical nonnormal resolvent. -/
theorem nonnormal_second_order {R : Type*} [Ring R]
    (r r0 d n0 t0 a b : R)
    (hl : r = r0-r0*d*r) (hr : r = r0-r*d*r0) :
    (n0+a)*r*(t0+b)-n0*r0*t0 =
      a*r0*t0+n0*r0*b-n0*r0*d*r0*t0+
        (a-n0*r0*d)*r*(b-d*r0*t0) := by
  have h2 : r = r0-r0*d*r0+r0*d*r*d*r0 := by
    calc
      r = r0-r0*d*r := hl
      _ = r0-r0*d*(r0-r*d*r0) := congrArg (fun x => r0-r0*d*x) hr
      _ = _ := by noncomm_ring
  have ha : a*r*t0 = a*r0*t0-a*r*d*r0*t0 := by
    calc
      _ = a*(r0-r*d*r0)*t0 := congrArg (fun x => a*x*t0) hr
      _ = _ := by noncomm_ring
  have hb : n0*r*b = n0*r0*b-n0*r0*d*r*b := by
    calc
      _ = n0*(r0-r0*d*r)*b := congrArg (fun x => n0*x*b) hl
      _ = _ := by noncomm_ring
  have hc : n0*r*t0 = n0*r0*t0-n0*r0*d*r0*t0+n0*r0*d*r*d*r0*t0 := by
    calc
      _ = n0*(r0-r0*d*r0+r0*d*r*d*r0)*t0 := congrArg (fun x => n0*x*t0) h2
      _ = _ := by noncomm_ring
  calc
    _ = n0*r*t0+a*r*t0+n0*r*b+a*r*b-n0*r0*t0 := by noncomm_ring
    _ = _ := by rw [ha,hb,hc]; noncomm_ring

theorem anchor_expense (κ μ B a δ d r : ℝ) (_hκ : 0 ≤ κ)
    (_hB : 0 < B) (hδ : 0 ≤ δ) (hr : r ≤ d)
    (h : δ = a-κ/B-μ) :
    Real.exp (κ*(2+d/B)+μ*d) ≤
      Real.exp (2*κ)*Real.exp (a*d)*Real.exp (-δ*r) := by
  rw [←Real.exp_add, ←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hr hδ
  have he : κ*(2+d/B)+μ*d = 2*κ+(κ/B+μ)*d := by ring
  have hc : κ/B+μ = a-δ := by linarith
  rw [he,hc]
  nlinarith

theorem exchange_product {R : Type*} [CommRing R] (a b x y : R) :
    (a+x)*(b+y)-a*b = a*y+b*x+x*y := by ring

theorem covariance_decompose {R : Type*} [CommRing R]
    (joint ma mb exchange : R) :
    joint+exchange-ma*mb = (joint-ma*mb)+exchange := by ring

theorem abs_difference (x y : ℝ) :
    abs (abs (x+y)-abs x) ≤ abs y := by
  rw [abs_le]
  constructor
  · have h := abs_add_le (x+y) (-y)
    rw [show x+y + -y = x by ring,abs_neg] at h
    linarith
  · have h := abs_add_le x y
    linarith

theorem square_sum {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ I, 0 ≤ f i) :
    (∑ i ∈ I, (f i)^2) ≤ (∑ i ∈ I, f i)^2 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx,Finset.sum_insert hx]
    have hs : 0 ≤ ∑ i ∈ s,f i := Finset.sum_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfx := hf x (Finset.mem_insert_self x s)
    have hi := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith [mul_nonneg hfx hs]

#print axioms nonnormal_second_order
#print axioms anchor_expense
#print axioms exchange_product
#print axioms covariance_decompose
#print axioms abs_difference
#print axioms square_sum
end WeightedRootHull
