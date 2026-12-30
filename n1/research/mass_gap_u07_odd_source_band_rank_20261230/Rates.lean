import ParityRank.Powers
import ParityRank.Events

/-! Finite power-law bounds under the two different rates for the actual lower edge. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver MeasureTheory
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable {n : ℕ} [NeZero n] {α : Type} [Fintype α] [DecidableEq α]
  {β m u v j : ℝ} {h r : ℕ} {μ : ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {D : Ω → Draw n α h}
variable {k a x z l t b y d c : ℝ} {S : Set Ω}
  (p : Physical D ν β m u v μ) (hS : MeasurableSet S)
  (ha : 0 < a) (hx : 1 ≤ x) (hk : x^(4*z-t) ≤ k) (hs : a*k ≤ ‖μ‖)
  (hc : 0 ≤ c) (hc' : c ≤ x^t)
  (hw : (∫ x, (D x).cost m ∂ν) ≤ c*k) (hz : cumulant D ν m μ ≤ c*k)
  (he : (∫ x, (D x).high m v ∂ν) ≤ x^(z-b+t)*k)
  (hn : 2+((2*h+r : ℕ) : ℝ) ≤ x^l)
  (h₁ : z+t+d ≤ b) (h₂ : l+2*t+d ≤ 4*z)
  (hr : ∀ᵐ x ∂ν, x ∈ S → approximable ((D x).array m u v) r (‖μ‖/2))
include p hS ha hx hk hs hc hc' hw hz he hn h₁ h₂ hr

theorem odd_rate (hj : u ≤ m*x^y) (h₃ : 2*y+2*t+d ≤ 4*z) :
    ν.real S ≤ price a d x := by
  have hp : 0 < x := by linarith
  have ht : 0 < k := lt_of_lt_of_le (by positivity) hk
  have h4 : 2*u ≤ (2*x^y)*m := by linarith
  exact quadratic_rank p hS ha ht hs hc (by positivity : 0 ≤ 2*x^(-d)) hw hz h4
    (he.trans ((high_power hx h₁ ht.le).trans (by linarith only [mul_nonneg (show 0 ≤ x^(-d) by positivity) ht.le])))
    (double_power hx h₂ h₃ hk hn hc hc') hr

theorem even_rate (hl : Integrable (fun x => appended (D x) m) ν)
    (hi : u * (∫ x, appended (D x) m ∂ν) ≤ x^(y-z+t)*k) (h₃ : y+t+d ≤ z) :
    ν.real S ≤ price a d x := by
  have hp : 0 < x := by linarith
  have ht : 0 < k := lt_of_lt_of_le (by positivity) hk
  have e : (∫ x, (D x).high m v ∂ν) + u * (∫ x, appended (D x) m ∂ν) ≤
      2*x^(-d)*k :=
    (add_le_add (he.trans (high_power hx h₁ ht.le))
      (hi.trans (high_power hx h₃ ht.le))).trans_eq (by ring)
  have h4 : (2+((2*h+r : ℕ) : ℝ))*c ≤ 5*x^(-d)*k :=
    (one_power hx h₂ hk hn hc hc').trans (by linarith only [mul_nonneg (show 0 ≤ x^(-d) by positivity) ht.le])
  exact linear_rank p hS ha ht hs hc (by positivity) hw hz hl e h4 hr

#print axioms ParityRank.odd_rate
#print axioms ParityRank.even_rate

end ParityRank
end
