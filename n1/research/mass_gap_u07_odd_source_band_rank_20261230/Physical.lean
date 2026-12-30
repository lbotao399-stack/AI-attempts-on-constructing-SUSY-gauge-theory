import ParityRank.Draw
import ParityRank.AltLaw

/-! Pay both low responses and the centered variance from the very same four-slot readings. -/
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

structure Physical (D : Ω → Draw n α h) (ν : Measure Ω) (β m u v : ℝ) (μ : ℂ) : Prop where
  support : ∀ᵐ x ∂ν, (D x).support β
  mass : 0 < m
  radius : 0 ≤ u
  small : u ≤ 1/2
  window : u ≤ v
  upper : 0 < v
  signal : Integrable (fun x => (D x).signal m) ν
  variance : Integrable (fun x => ‖(D x).signal m - μ‖^2) ν
  four : Integrable (fun x => (D x).woven m) ν
  cost : Integrable (fun x => (D x).cost m) ν
  tail : Integrable (fun x => (D x).high m v) ν

variable (a : Physical D ν β m u v μ)
include a

omit [DecidableEq α] in
theorem Physical.paid :
    (∫ x, ‖(D x).signal m - μ‖^2 ∂ν) ≤
      VacuumRank.center (∫ x, (D x).woven m ∂ν) μ (∫ x, (D x).signal m ∂ν) (ν.real Set.univ)
        + ∫ x, (D x).cost m ∂ν :=
  VacuumRank.variance_paid _ a.four a.signal a.variance a.cost
    (Filter.Eventually.of_forall fun x => (D x).center_bound a.mass)

omit [IsFiniteMeasure ν] in
theorem Physical.read (hj : 2*u ≤ j*m) :
    Reading (fun x => (D x).F) (fun x => (D x).G)
      (fun x => (D x).K m) (fun x => (D x).T m)
      (fun x => masks (D x).U (inside u)) (fun x => (D x).mid u v)
      (fun x => masks (D x).U (ParityRank.upper v))
      (fun x => kinetic (masks (D x).U (reciprocal u)) (overlap (D x).U))
      h (2*u) j m μ (fun x => (D x).cost m) (fun x => (D x).high m v) ν := by
  refine ⟨hj,a.variance,a.cost,a.tail,?_⟩
  filter_upwards [a.support] with x h₁
  obtain ⟨hU,hF,hG⟩ := h₁
  exact ⟨actual_cut hU a.mass (D x).F (D x).G hF hG a.radius a.small a.window,
    (D x).reserve m,pay_Z m ((D x).F*(D x).T m) ((D x).G*(D x).T m) ((D x).Z m) (D x).Y,
    pay_rows m ((D x).F*(D x).T m) ((D x).G*(D x).T m) ((D x).Z m) (D x).Y,
    outside_price hU a.mass a.upper (D x).F (D x).G (D x).A (D x).B⟩

#print axioms ParityRank.Physical
#print axioms ParityRank.Physical.paid
#print axioms ParityRank.Physical.read

end ParityRank
end
