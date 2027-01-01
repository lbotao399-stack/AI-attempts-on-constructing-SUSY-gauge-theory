import FrozenIntegral.Marked

/-! The frozen links carry the original normalized SU(2) Haar product. Frames and conditional bonds use the full uniform reference law, including coordinates not read by the component. -/
namespace XuGap.FrozenIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Filter Topology MeasureTheory
open scoped ENNReal
variable {m : ℕ} {I J B T : Type} [Fintype I] [Fintype B] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq B] [Nonempty J] [Nonempty T]
    [MeasurableSpace J] [MeasurableSpace T] [MeasurableSingletonClass J] [MeasurableSingletonClass T]

def uniform (J : Type) [Fintype J] [MeasurableSpace J] : Measure J :=
  (Fintype.card J : ℝ≥0∞)⁻¹ • Measure.count

theorem unit (J : Type) [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] :
    IsProbabilityMeasure (uniform J) := by
  constructor
  rw [uniform,Measure.smul_apply,smul_eq_mul,Measure.count_apply_finite _ Set.finite_univ]
  simp [ENNReal.inv_mul_cancel]

def law (fr : Finset (Link m)) (I J B T : Type) [Fintype I] [Fintype J] [Fintype B] [Fintype T]
    [DecidableEq I] [DecidableEq B] [MeasurableSpace J] [MeasurableSpace T] :=
  (Measure.pi (fun _ : fr => gaugeHaar)).prod ((uniform (I → J)).prod (uniform (B → T)))

theorem probability (fr : Finset (Link m)) : IsProbabilityMeasure (law fr I J B T) := by
  haveI := unit (I → J)
  haveI := unit (B → T)
  unfold law
  infer_instance

omit [Nonempty J] in
theorem uniform_integral (f : J → ℝ) : (∫ x, f x ∂uniform J) = (∑ x, f x) / Fintype.card J := by
  rw [uniform,integral_smul_measure,integral_count]
  simp [div_eq_mul_inv,mul_comm]

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.uniform
#print axioms XuGap.FrozenIntegral.unit
#print axioms XuGap.FrozenIntegral.law
#print axioms XuGap.FrozenIntegral.probability
#print axioms XuGap.FrozenIntegral.uniform_integral
