import ChargeLimit.EquationHopping

/-! Both derivatives of the overlap matrix on the admitted region.
Uses the projector differential from Paper.Smooth. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

variable (r : Bool) (cut : Lattice N) (V : GaugeField N) (e : Edge N) (a : Fin 3)

def velocity : FieldOp N :=
  onSpin gammaFive * ∑ i, (-((1/2:ℝ) • (hop r cut V e a i + star (hop r cut V e a i))) +
    onSpin (gamma i) * ((1/2:ℝ) • (hop r cut V e a i - star (hop r cut V e a i))))

def dirac : FieldOp N :=
  onSpin gammaFive * fderiv ℝ YM.CF.projector (hermitianWilson cut V) (velocity r cut V e a)

lemma velocity_deriv :
    HasDerivAt (fun t => hermitianWilson cut (turn r e a t V)) (velocity r cut V e a) 0 := by
  unfold hermitianWilson wilson velocity
  refine HasDerivAt.const_mul _ (HasDerivAt.const_add _ (HasDerivAt.fun_sum fun i _ => ?_))
  have h := hop_deriv r cut V e a i
  exact (((h.fun_add h.star).fun_const_smul (1/2:ℝ)).const_sub 1).fun_add
    (((h.fun_sub h.star).fun_const_smul (1/2:ℝ)).const_mul _)

lemma velocity_cont : Continuous (fun V => velocity r cut V e a) := by
  unfold velocity
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  have h := hop_cont r cut e a i
  exact ((h.add h.star).const_smul (1/2:ℝ)).neg.add
    (continuous_const.mul ((h.sub h.star).const_smul (1/2:ℝ)))

theorem dirac_deriv (h : ∀ᶠ t in 𝓝 (0:ℝ), Regular (turn r e a t V)) :
    HasDerivAt (fun t => overlap cut (turn r e a t V)) (dirac r cut V e a) 0 := by
  have hv : Regular V := by simpa only [turn_zero] using h.self_of_nhds
  have f : HasFDerivAt YM.CF.projector (fderiv ℝ YM.CF.projector (hermitianWilson cut V))
      (hermitianWilson cut (turn r e a 0 V)) := by
    rw [turn_zero]
    exact (projector_deriv _ (regular_slack cut V hv)).1
  have k : HasDerivAt (fun t => (1/2:ℝ) • ((1:FieldOp N)-onSpin gammaFive) +
      onSpin gammaFive * YM.CF.projector (hermitianWilson cut (turn r e a t V)))
      (dirac r cut V e a) 0 :=
    ((f.comp_hasDerivAt (0:ℝ) (velocity_deriv r cut V e a)).const_mul _).const_add _
  refine k.congr_of_eventuallyEq (h.mono fun t ht => ?_)
  dsimp only
  rw [← overlap_is cut _ ht,overlap_split,hermitian_is]

lemma dirac_cont : ContinuousOn (fun V => dirac r cut V e a) {V | Regular V} := by
  intro V h
  have f : ContinuousAt (fun V => fderiv ℝ YM.CF.projector (hermitianWilson cut V)) V :=
    ContinuousAt.comp (projector_deriv _ (regular_slack cut V h)).2 (hermitian_continuous cut).continuousAt
  exact (continuousAt_const.mul (f.clm_apply (velocity_cont r cut e a).continuousAt)).continuousWithinAt

theorem dirac_left : dirac false cut V e a = overlapSlope cut V e a := by
  simp only [dirac,velocity,hop_left]
  rfl

end ChargeLimit.Equation
