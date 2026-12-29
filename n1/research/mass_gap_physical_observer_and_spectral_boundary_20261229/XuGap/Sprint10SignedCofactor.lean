import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A finite signed spectator identity for the even mass polynomial.
The index is a quartet label, including repeated heights. The differentiable
functions a, r and b stand for the massive factor, the insertion (1-c²)
and the moving test, respectively. The far field is shared by all labels.
-/

noncomputable section
namespace XuGap.Sprint10
open Finset
variable {ι : Type*} [DecidableEq ι]

def far (s : Finset ι) (a d θ : ι → ℝ) : ℝ :=
  ∑ k ∈ s, θ k * d k / a k

def near (s : Finset ι) (a d θ : ι → ℝ) (j : ι) : ℝ :=
  ∑ k ∈ s.erase j, (1 - θ k) * d k * ∏ l ∈ (s.erase j).erase k, a l

/-- Only the far support needs a denominator. A zero may be a spectator. -/
theorem spectator_split (s : Finset ι) (a d θ : ι → ℝ) (j : ι) (hj : j ∈ s)
    (hz : ∀ k ∈ s, a k = 0 → θ k = 0) (hoff : θ j = 0) :
    (∑ k ∈ s.erase j, (∏ l ∈ (s.erase j).erase k, a l) * d k) =
      near s a d θ j + (∏ l ∈ s.erase j, a l) * far s a d θ := by
  unfold near far
  rw [← Finset.add_sum_erase s (fun k => θ k * d k / a k) hj, hoff, zero_mul,
    zero_div, zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_prod_erase (s.erase j) a hk]
  by_cases h : a k = 0
  · rw [hz k (Finset.mem_of_mem_erase hk) h]
    simp [mul_comm]
  · have hc : a k * (θ k * d k / a k) = θ k * d k := mul_div_cancel₀ _ h
    linear_combination - (∏ l ∈ (s.erase j).erase k, a l) * hc

def weight (s : Finset ι) (a : ι → ℝ → ℝ) (r b : ℝ → ℝ) (j : ι) (t : ℝ) : ℝ :=
  b t * r t * ∏ l ∈ s.erase j, a l t

/-- b' remains explicit, even if b vanishes at the evaluation point.
The condition b θ = 0 need hold only at that point. -/
theorem weight_deriv (s : Finset ι) (a : ι → ℝ → ℝ) (d θ : ι → ℝ)
    (r b : ℝ → ℝ) (t dr db : ℝ) (j : ι) (hj : j ∈ s)
    (ha : ∀ k ∈ s, HasDerivAt (a k) (d k) t)
    (hr : HasDerivAt r dr t) (hb : HasDerivAt b db t)
    (hz : ∀ k ∈ s, a k t = 0 → θ k = 0) (hoff : b t * θ j = 0) :
    HasDerivAt (weight s a r b j)
      ((db * r t + b t * dr) * (∏ l ∈ s.erase j, a l t) +
        b t * r t * near s (fun k => a k t) d θ j +
        weight s a r b j t * far s (fun k => a k t) d θ) t := by
  have hp := HasDerivAt.finset_prod (u := s.erase j) (f := a) (f' := d)
    (fun i hi => ha i (Finset.mem_of_mem_erase hi))
  simp only [smul_eq_mul] at hp
  unfold weight
  convert (hb.mul hr).mul hp using 1
  rcases mul_eq_zero.mp hoff with hm | hm
  · rw [hm]; ring
  · rw [spectator_split s (fun k => a k t) d θ j hj hz hm]
    ring

end XuGap.Sprint10
#print axioms XuGap.Sprint10.spectator_split
#print axioms XuGap.Sprint10.weight_deriv
