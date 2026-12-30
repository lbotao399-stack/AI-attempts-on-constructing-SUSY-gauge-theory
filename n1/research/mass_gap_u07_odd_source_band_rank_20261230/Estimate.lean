import ParityRank.Physical

/-! Quantitative exclusion of any low-rank approximation at half the scalar signal. -/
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

def cumulant (D : Ω → Draw n α h) (ν : Measure Ω) (m : ℝ) (μ : ℂ) :=
  VacuumRank.center (∫ x, (D x).woven m ∂ν) μ (∫ x, (D x).signal m ∂ν) (ν.real Set.univ)

def appended (p : Draw n α h) (m : ℝ) :=
  size (p.F * p.T m) + size (p.G * p.T m)

variable (a : Physical D ν β m u v μ)
include a

theorem Physical.quadratic (hj : 2*u ≤ j*m)
    {S : Set Ω} (hS : MeasurableSet S)
    (hw : ∀ᵐ x ∂ν, x ∈ S → approximable ((D x).array m u v) r (‖μ‖/2)) :
    ν.real S * (‖μ‖^2/16) ≤ cumulant D ν m μ +
      (1+((2*h+r : ℕ) : ℝ)+j^2) * (∫ x, (D x).cost m ∂ν) +
      ‖μ‖ * ∫ x, (D x).high m v ∂ν := by
  refine ((a.read hj).estimate hS hw).trans ?_
  refine (add_le_add (add_le_add a.paid le_rfl) le_rfl).trans_eq ?_
  unfold cumulant
  ring

theorem Physical.linear (hl : Integrable (fun x => appended (D x) m) ν)
    {S : Set Ω} (hS : MeasurableSet S)
    (hw : ∀ᵐ x ∂ν, x ∈ S → approximable ((D x).array m u v) r (‖μ‖/2)) :
    ν.real S * (‖μ‖^2/16) ≤ cumulant D ν m μ +
      (1+((2*h+r : ℕ) : ℝ)) * (∫ x, (D x).cost m ∂ν) +
      ‖μ‖ * ((∫ x, (D x).high m v ∂ν) + u * ∫ x, appended (D x) m ∂ν) := by
  have hq : 2*u ≤ 2*u/m*m := (div_mul_cancel₀ _ a.mass.ne').symm.le
  have hu : 0 ≤ 2*u := mul_nonneg (by norm_num) a.radius
  have hi := a.tail.add (hl.const_mul (2*u/2))
  refine ((a.read hq).linear_cost hu hi hS hw).trans ?_
  refine (add_le_add (add_le_add a.paid le_rfl) le_rfl).trans_eq ?_
  have he : (∫ x, (D x).high m v + (2*u/2)*appended (D x) m ∂ν) =
      (∫ x, (D x).high m v ∂ν) + u * ∫ x, appended (D x) m ∂ν := by
    rw [integral_add a.tail (hl.const_mul _),integral_const_mul]
    ring
  rw [← he,cumulant]
  unfold tailBill appended
  ring

#print axioms ParityRank.cumulant
#print axioms ParityRank.appended
#print axioms ParityRank.Physical.quadratic
#print axioms ParityRank.Physical.linear

end ParityRank
end
