import XuGap.BallSmooth

/-!
# Strong continuity and the uniform variation estimate before the output cutoff
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q A B : Module.End ℂ D}
    [CompleteSpace H] (a : Spatial → ObservationOrbit N)
    (h : ∀ t x, Continuous (fun y => (a y).U t x)) (p : FullPowerDomain N)

omit [CompleteSpace H] in
include h in
theorem average_continuous (f : TimeTest) (x : H) :
    Continuous (fun y => (a y).average f x) := by
  unfold ObservationOrbit.average
  refine continuous_of_dominated (fun y => ((a y).integrable f x).aestronglyMeasurable)
    (fun y => ?_) (f.integrable.norm.mul_const ‖x‖) ?_
  · filter_upwards with t
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((a y).cost t x) (norm_nonneg _)
  filter_upwards with t
  exact continuous_const.smul (h t x)

include h in
theorem variation_continuous (q : OddChargeCore N Γ Q) (f : TimeTest) (x : D) :
    Continuous (fun y => (gradedAction Q false ((a y).smear p f) x : H)) := by
  have l : Continuous (fun y => (N ((a y).smear p f x) : H)) := by
    have e (y : Spatial) : (N ((a y).smear p f x) : H) =
        (a y).average (timeCommute f) x + (a y).average f (N x) := by
      have d := DFunLike.congr_fun ((a y).smear_deriv p q.energy f) x
      rw [gradedAction_even,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
        sub_eq_iff_eq_add] at d
      exact congrArg Subtype.val d
    simp_rw [e]
    exact (average_continuous a h _ _).add (average_continuous a h _ _)
  simp only [gradedAction_even,LinearMap.sub_apply,Module.End.mul_apply,Submodule.coe_sub]
  refine Continuous.sub ?_ (average_continuous a h f (Q x))
  obtain ⟨K,_,k⟩ := q.control
  rw [continuous_iff_continuousAt]
  intro y
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have j := (tendsto_iff_norm_sub_tendsto_zero.mp (l.tendsto y)).const_mul K
  rw [mul_zero] at j
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) j
  simpa only [map_sub,Submodule.coe_norm,Submodule.coe_sub] using
    k ((a z).smear p f x - (a y).smear p f x)

def smearCost (f : TimeTest) := ∫ t, ‖f t‖

def ballCost (f : TimeTest) :=
  (8 * (smearCost f + smearCost (timeCommute f)) + smearCost f * 8) * 2

theorem smearCost_nonneg (f : TimeTest) : 0 ≤ smearCost f :=
  integral_nonneg fun _ => norm_nonneg _

theorem ballCost_nonneg (f : TimeTest) : 0 ≤ ballCost f := by
  have h₁ := smearCost_nonneg f
  have h₂ := smearCost_nonneg (timeCommute f)
  unfold ballCost
  positivity

theorem ObservationOrbit.variation_cost (v : ObservationOrbit N) (g : PowerCore N)
    (c : ∀ x, ‖Q x‖ ≤ 8 * ‖N x‖) (f : TimeTest) (x : D) {M : ℝ}
    (l : ‖N x‖ ≤ 2 * M) :
    ‖gradedAction Q false (v.smear p f) x‖ ≤ ballCost f * M := by
  have j : ∀ y, ‖gradedAction N false (v.smear p f) y‖ ≤ smearCost (timeCommute f)*‖y‖ := by
    rw [v.smear_deriv p g]
    exact v.smear_norm p _
  refine (charge_cost g (by norm_num : (0:ℝ) ≤ 8) (smearCost_nonneg f)
    (smearCost_nonneg _) c (v.smear_norm p f) j x).trans ?_
  unfold ballCost
  rw [mul_assoc _ 2 M]
  have h₁ := smearCost_nonneg f
  have h₂ := smearCost_nonneg (timeCommute f)
  exact mul_le_mul_of_nonneg_left l (by positivity)

#print axioms XuGap.average_continuous
#print axioms XuGap.variation_continuous
#print axioms XuGap.smearCost_nonneg
#print axioms XuGap.ballCost_nonneg
#print axioms XuGap.ObservationOrbit.variation_cost

end XuGap
