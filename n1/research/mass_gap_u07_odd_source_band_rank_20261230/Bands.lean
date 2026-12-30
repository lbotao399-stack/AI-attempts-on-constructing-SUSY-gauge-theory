import ParityRank.Estimate
import ParityRank.Normalize

/-! Rank and approximate-rank events from the two positive tagged estimates. -/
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
variable {k a c d g : ℝ} {S : Set Ω}
  (p : Physical D ν β m u v μ)
  (hS : MeasurableSet S)
  (ha : 0 < a) (hk : 0 < k) (hs : a*k ≤ ‖μ‖)
  (hc : 0 ≤ c) (hd : 0 ≤ d)
  (hw : (∫ x, (D x).cost m ∂ν) ≤ c*k) (hz : cumulant D ν m μ ≤ c*k)

include p hS ha hk hs hc hd hw hz

theorem quadratic_rank (hj : 2*u ≤ j*m)
    (he : (∫ x, (D x).high m v ∂ν) ≤ d*k)
    (hh : (2+((2*h+r : ℕ) : ℝ)+j^2)*c ≤ g*k)
    (hr : ∀ᵐ x ∂ν, x ∈ S → approximable ((D x).array m u v) r (‖μ‖/2)) :
    ν.real S ≤ 16*(g/a^2 + d/a) := by
  exact pay_three hk ha hs hc hd (by positivity) hw hz he (p.quadratic hj hS hr)
    (by rw [show 1+(1+((2*h+r:ℕ):ℝ)+j^2) = 2+((2*h+r:ℕ):ℝ)+j^2 by ring]; exact hh)

theorem linear_rank (hl : Integrable (fun x => appended (D x) m) ν)
    (he : (∫ x, (D x).high m v ∂ν) + u * (∫ x, appended (D x) m ∂ν) ≤ d*k)
    (hh : (2+((2*h+r : ℕ) : ℝ))*c ≤ g*k)
    (hr : ∀ᵐ x ∂ν, x ∈ S → approximable ((D x).array m u v) r (‖μ‖/2)) :
    ν.real S ≤ 16*(g/a^2 + d/a) := by
  exact pay_three hk ha hs hc hd (by positivity) hw hz he (p.linear hl hS hr)
    (by rw [show 1+(1+((2*h+r:ℕ):ℝ)) = 2+((2*h+r:ℕ):ℝ) by ring]; exact hh)

#print axioms ParityRank.quadratic_rank
#print axioms ParityRank.linear_rank

end ParityRank
end
