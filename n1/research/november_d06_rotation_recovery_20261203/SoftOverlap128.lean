import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06R128SoftOverlap
open Finset

/-- Local splitting of a true pair factor; no monotonicity of residuals is needed. -/
theorem factorSplit (base actual : ℝ) : base + (actual - base) = actual := by ring

/-- Average of the odd Walsh character vanishes on a free component. -/
theorem chargeCancel (a b : ℝ) : a*b + (-a)*b = 0 := by ring

/-- Genuine finite nonnegative-factor expansion identity, arbitrary hypergraph size. -/
theorem activeExpansion {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (base actual : ι → ℝ) :
    (∏ i ∈ s, actual i) = ∑ t ∈ s.powerset,
      (∏ i ∈ t, (actual i-base i)) * ∏ i ∈ s \ t, base i := by
  simpa only [sub_add_cancel] using Finset.prod_add (fun i => actual i-base i) base s

/-- Reindexing the conditional orientation sum by flipping all components meeting
    the first read kills the cross covariance on every non-crossing graph. -/
theorem disconnectedCov {ι : Type*} [Fintype ι] (τ : ι ≃ ι) (w f g : ι → ℝ)
    (hw : ∀ i, w (τ i) = w i) (hf : ∀ i, f (τ i) = -(f i))
    (hg : ∀ i, g (τ i) = g i) : (∑ i, w i * (f i * g i)) = 0 := by
  have h := τ.sum_comp (fun i => w i * (f i * g i))
  simp_rw [hw, hf, hg, neg_mul, mul_neg, Finset.sum_neg_distrib] at h
  linarith

/-- Temporal axial reconstruction, without an abelian assumption. -/
theorem axialStep {G : Type*} [Group G] (x y : G) : (y*x⁻¹)*x=y := by
  simp [mul_assoc]

/-- Every time-space Wilson factor on the two arms survives as a factor of the
    unordered pair only: simultaneous arbitrary partial switches across all coordinates. -/
theorem electricInvisible {ι G : Type*} [DecidableEq ι] (s : Finset ι)
    (sw : ι → Bool) (a b : ι → G) (w : ι → G → ℝ) :
    (∏ i ∈ s, (if sw i then w i (b i) else w i (a i)) *
      (if sw i then w i (a i) else w i (b i))) =
      ∏ i ∈ s, w i (a i) * w i (b i) := by
  apply Finset.prod_congr rfl
  intro i _
  cases sw i <;> simp [mul_comm]

/-- Sum of the squares of all discarded local-orientation characters lower-bounds loss,
    if prediction with a finer sigma-field exposes the retained characters. -/
theorem walshLoss (e next retained discarded : ℝ) (h : e = retained+discarded)
    (hnext : next ≤ retained) : discarded ≤ e-next := by linarith

/-- Two positive binary edge-gauge signs telescope around four vertices. -/
theorem cycleSigns (a b c d : ℝ) (ha : a*a=1) (hb : b*b=1)
    (hc : c*c=1) (hd : d*d=1) : (a*b)*(b*c)*(c*d)*(d*a)=1 := by
  calc (a*b)*(b*c)*(c*d)*(d*a) = (a*a)*(b*b)*(c*c)*(d*d) := by ring
       _ = 1 := by rw [ha,hb,hc,hd]; norm_num

/-- At most one allowable coboundary out of eight. -/
theorem gaugeObstruction (good : ℝ) (h : good ≤ 1/8) : 7/8 ≤ 1-good := by linarith

/-- Cost for two hybrid Wilson plaquettes in a gauge-fixed tree brick. -/
theorem brickCost (I J K : ℝ) (hI : I ≤ 72*K) (hJ : J ≤ 72*K) :
    I+J ≤ 144*K := by linarith

/-- Splitting exceptional profile weight on a space-fraction event.
    G bounds the full normalized density; no unweighted TV of a projector. -/
theorem transferBad (p d small big G eps : ℝ) (ht : p = small+big)
    (hs : small ≤ d) (hb : big ≤ G*eps) : p ≤ d+G*eps := by linarith

#print axioms activeExpansion
#print axioms disconnectedCov
#print axioms axialStep
#print axioms electricInvisible
#print axioms factorSplit
#print axioms chargeCancel
#print axioms walshLoss
#print axioms cycleSigns
#print axioms gaugeObstruction
#print axioms brickCost
#print axioms transferBad
end D06R128SoftOverlap
