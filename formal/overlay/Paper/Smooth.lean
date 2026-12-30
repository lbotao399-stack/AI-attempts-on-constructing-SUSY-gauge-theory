import Paper.Vary

/-! # The derivative of the overlap operator along a link -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
section
open YM.CF
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
lemma series_smooth : ContDiffOn ℝ 1 (fun B : Op n => ∑' k, SignScalar.c k • B^k) (Metric.eball 0 1) := by
  let p := FormalMultilinearSeries.ofScalars (Op n) SignScalar.c
  have r : (1:ENNReal) ≤ p.radius := by
    have := p.le_radius_of_bound (r:=1) 1 fun k => by
      rw [FormalMultilinearSeries.ofScalars_norm]; simpa using SignScalar.c_norm k
    simpa using this
  have a := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos r)).analyticOnNhd
  have e : p.sum=fun B : Op n => ∑' k, SignScalar.c k • B^k := FormalMultilinearSeries.ofScalarsSum_eq_tsum _
  rw [e] at a
  exact (a.mono (Metric.eball_subset_eball r)).contDiffOn (Metric.isOpen_eball.uniqueDiffOn)
lemma slack_open : IsOpen {A : Op n | ‖slack A‖<1} := isOpen_lt continuous_slack.norm continuous_const
lemma projector_smooth : ContDiffOn ℝ 1 (projector (n:=n)) {A : Op n | ‖slack A‖<1} := by
  have s : ContDiff ℝ 1 (slack (n:=n)) := by unfold slack; fun_prop
  have g : ContDiffOn ℝ 1 (rsEval (n:=n)) {A : Op n | ‖slack A‖<1} := by
    refine series_smooth.comp s.contDiffOn fun A h => ?_
    rw [Metric.mem_eball,edist_zero_right,← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr h
  unfold projector polarity
  exact (contDiffOn_const.add (((contDiff_id.const_smul (1/16:ℝ)).contDiffOn).mul g)).const_smul (1/2:ℝ)
/-- The derivative of the projector is continuous. -/
lemma projector_deriv (A : Op n) (h : ‖slack A‖<1) : HasFDerivAt projector (fderiv ℝ (projector (n:=n)) A) A ∧
    ContinuousAt (fderiv ℝ (projector (n:=n))) A :=
  ⟨((projector_smooth.contDiffAt (slack_open.mem_nhds h)).differentiableAt one_ne_zero).hasFDerivAt,
    ((projector_smooth.continuousOn_fderiv_of_isOpen slack_open le_rfl).continuousAt (slack_open.mem_nhds h))⟩
end

/-- Derivatives of matrices are derivatives of the entries. -/
lemma matrix_deriv {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ}
    (h : ∀ p q, HasDerivAt (fun t => A t p q) (A' p q) 0) : HasDerivAt A A' 0 := by
  have e : A=fun t => ∑ p, ∑ q, A t p q • Matrix.single p q (1:ℂ) := by
    funext t; conv_lhs => rw [matrix_eq_sum_single (A t)]
    simp
  have e' : A'=∑ p, ∑ q, A' p q • Matrix.single p q (1:ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single A']
    simp
  rw [e,e']
  exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => (h p q).smul_const _

variable {N : ℕ+} (cut : Lattice N) (V : GaugeField N) (l : Lattice N × Fin 4) (a : Fin 3)
lemma adjoint_arc (g : SU2) (b c) : HasDerivAt (fun t => adjoint (arc a t*g) b c) ((ad (I • pauli a)*adjoint g) b c) 0 := by
  have h : ∀ d, HasDerivAt (fun t => adjoint (arc a t) b d) (ad (I • pauli a) b d) 0 := fun d =>
    adjoint_deriv (arc_zero a) (fun i j => by simpa using arc_deriv a i j) b d
  simp only [adjoint_mul,Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun d _ => (h d).mul_const _
/-- The derivative of the covariant translation. -/
def hoppingSlope (i : Fin 4) : FieldOp N := of fun p q => if p.1 + unitStep i = q.1 then
    (if p.1 i = cut i then -1 else 1) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 *
      (if (p.1,i) = l then ad (I • pauli a)*adjoint (V (p.1,i)) else 0) p.2.2 q.2.2) else 0
lemma hopping_deriv (i) : HasDerivAt (fun t => hopping cut (turnLink l a t V) i) (hoppingSlope cut V l a i) 0 := by
  refine matrix_deriv fun p q => ?_
  simp only [hopping,hoppingSlope,of_apply]
  split_ifs with h k m m
  · refine HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
    simp only [turnLink,m,Function.update_self]; exact adjoint_arc a _ _ _
  · refine HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
    simp only [turnLink,Function.update_of_ne m]; exact hasDerivAt_const _ _
  · refine HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
    simp only [turnLink,m,Function.update_self]; exact adjoint_arc a _ _ _
  · refine HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
    simp only [turnLink,Function.update_of_ne m]; exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
lemma hoppingSlope_continuous (i) : Continuous fun V : GaugeField N => hoppingSlope cut V l a i := by
  refine continuous_matrix fun p q => ?_
  simp only [hoppingSlope,of_apply]
  split_ifs
  all_goals first | exact continuous_const | skip
  all_goals exact continuous_const.mul (continuous_const.mul ((continuous_const.mul (adjoint_continuous.comp (continuous_apply (p.1,i)))).matrix_elem _ _))
/-- The derivative of the hermitian Wilson operator. -/
def hermitianSlope : FieldOp N := onSpin gammaFive * ∑ i, (-((1/2:ℝ) • (hoppingSlope cut V l a i + star (hoppingSlope cut V l a i))) +
    onSpin (gamma i) * ((1/2:ℝ) • (hoppingSlope cut V l a i - star (hoppingSlope cut V l a i))))
lemma hermitian_deriv : HasDerivAt (fun t => hermitianWilson cut (turnLink l a t V)) (hermitianSlope cut V l a) 0 := by
  unfold hermitianWilson wilson hermitianSlope
  refine HasDerivAt.const_mul _ (HasDerivAt.const_add _ (HasDerivAt.fun_sum fun i _ => ?_))
  have h := hopping_deriv cut V l a i
  exact (((h.fun_add h.star).fun_const_smul (1/2:ℝ)).const_sub 1).fun_add (((h.fun_sub h.star).fun_const_smul (1/2:ℝ)).const_mul _)
lemma hermitianSlope_continuous : Continuous fun V : GaugeField N => hermitianSlope cut V l a := by
  unfold hermitianSlope
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  have h := hoppingSlope_continuous cut l a i
  exact ((h.add h.star).const_smul (1/2:ℝ)).neg.add (continuous_const.mul ((h.sub h.star).const_smul (1/2:ℝ)))
lemma regular_slack (h : Regular V) : letI : CStarAlgebra (FieldOp N) := YM.CF.opCStarAlgebra; ‖YM.CF.slack (hermitianWilson cut V)‖<1 := by
  letI : CStarAlgebra (FieldOp N) := YM.CF.opCStarAlgebra
  have s := YM.CF.Lat.band adjointHom V cut (plaq_regular V h)
  rw [hermitian_is] at s
  exact s.good.trans_lt YM.CF.rho_lt
/-- The derivative of the overlap operator in terms of the projector. -/
def overlapSlope : FieldOp N := onSpin gammaFive*fderiv ℝ YM.CF.projector (hermitianWilson cut V) (hermitianSlope cut V l a)
lemma overlap_deriv (h : ∀ᶠ t in nhds (0:ℝ), Regular (turnLink l a t V)) :
    HasDerivAt (fun t => overlap cut (turnLink l a t V)) (overlapSlope cut V l a) 0 := by
  have r : Regular V := by simpa only [turnLink_zero] using h.self_of_nhds
  have d := hermitian_deriv cut V l a
  have f := (projector_deriv _ (regular_slack cut V r)).1
  have f' : HasFDerivAt YM.CF.projector (fderiv ℝ YM.CF.projector (hermitianWilson cut V)) (hermitianWilson cut (turnLink l a 0 V)) := by
    rw [turnLink_zero]; exact f
  have k : HasDerivAt (fun t => (1/2:ℝ) • ((1:FieldOp N)-onSpin gammaFive)+onSpin gammaFive*YM.CF.projector (hermitianWilson cut (turnLink l a t V)))
      (overlapSlope cut V l a) 0 := ((f'.comp_hasDerivAt (0:ℝ) d).const_mul _).const_add _
  refine k.congr_of_eventuallyEq (h.mono fun t ht => ?_)
  dsimp only
  rw [← overlap_is cut _ ht,overlap_split,hermitian_is]
lemma overlapSlope_continuous : ContinuousOn (fun V : GaugeField N => overlapSlope cut V l a) {V | Regular V} := by
  intro V h
  have f : ContinuousAt (fun V : GaugeField N => fderiv ℝ YM.CF.projector (hermitianWilson cut V)) V :=
    ContinuousAt.comp (projector_deriv _ (regular_slack cut V h)).2 (hermitian_continuous cut).continuousAt
  exact (continuousAt_const.mul (f.clm_apply (hermitianSlope_continuous cut l a).continuousAt)).continuousWithinAt
end
end Paper
