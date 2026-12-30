import ParityRank.Bands

/-! The effective-rank estimate includes the original whole-height rank event. -/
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

def shortage (D : Ω → Draw n α h) (u v : ℝ) (r : ℕ) : Set Ω :=
  {x | ((D x).mid u v).rank ≤ r}

omit [MeasurableSpace Ω] in
theorem shortage_implies (D : Ω → Draw n α h) (m u v : ℝ) (r : ℕ)
    (μ : ℂ) (x : Ω) (hx : x ∈ shortage D u v r) :
    approximable ((D x).array m u v) r (‖μ‖/2) :=
  exact_band hx _ _ _ (by positivity)

include p ha hk hs hc hd hw hz

theorem odd_price (hj : 2*u ≤ j*m)
    (he : (∫ x, (D x).high m v ∂ν) ≤ d*k)
    (hh : (2+((2*h+r : ℕ) : ℝ)+j^2)*c ≤ g*k)
    (hr : MeasurableSet (shortage D u v r)) :
    ν.real (shortage D u v r) ≤ 16*(g/a^2 + d/a) :=
  quadratic_rank p hr ha hk hs hc hd hw hz hj he hh
    (Filter.Eventually.of_forall (shortage_implies D m u v r μ))

theorem even_price (hl : Integrable (fun x => appended (D x) m) ν)
    (he : (∫ x, (D x).high m v ∂ν) + u * (∫ x, appended (D x) m ∂ν) ≤ d*k)
    (hh : (2+((2*h+r : ℕ) : ℝ))*c ≤ g*k)
    (hr : MeasurableSet (shortage D u v r)) :
    ν.real (shortage D u v r) ≤ 16*(g/a^2 + d/a) :=
  linear_rank p hr ha hk hs hc hd hw hz hl he hh
    (Filter.Eventually.of_forall (shortage_implies D m u v r μ))

#print axioms ParityRank.shortage
#print axioms ParityRank.shortage_implies
#print axioms ParityRank.odd_price
#print axioms ParityRank.even_price

end ParityRank
end
