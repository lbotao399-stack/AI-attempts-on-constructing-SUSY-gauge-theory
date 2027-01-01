import ActualFineGroupMarkReceiver
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.OfScalars

/-! Actual operator-norm analyticity gives differentiability of the
same owner sign series at every admitted H. This is not inferred from
the previously proved endpoint Lipschitz bound. The sign is NOT
asserted to be a selfadjoint spectral sign outside the physical band. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Arc
open Paper Matrix YM.CF NormedSpace
open scoped Matrix.Norms.L2Operator ENNReal
attribute [local instance] YM.CF.opCStarAlgebra
variable {n:Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Narrow analytic coefficient-series argument of owner Paper.Smooth. -/
theorem rsSeries_differentiable (B:Op n) (h:‖B‖<1) :
    DifferentiableAt ℝ (fun B:Op n=>∑' k,SignScalar.c k • B^k) B := by
  let p:=FormalMultilinearSeries.ofScalars (Op n) SignScalar.c
  have hrad : (1:ENNReal)≤p.radius := by
    apply p.le_radius_of_bound (r:=1) 1
    intro k
    rw [FormalMultilinearSeries.ofScalars_norm]
    simpa using SignScalar.c_norm k
  have hB : B∈Metric.eball (0:Op n) p.radius := by
    apply Metric.eball_subset_eball hrad
    rw [Metric.mem_eball,edist_zero_right,←ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr h
  have ha := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos hrad)).analyticOnNhd B hB
  have he : p.sum=(fun B:Op n=>∑' k,SignScalar.c k • B^k) := FormalMultilinearSeries.ofScalarsSum_eq_tsum _
  rw [he] at ha
  exact ha.differentiableAt

theorem actual_rsEval_differentiable (A:Op n) (h:‖slack A‖<1) :
    DifferentiableAt ℝ (rsEval (n:=n)) A := by
  have hs : DifferentiableAt ℝ (slack (n:=n)) A := by unfold slack; fun_prop
  exact (rsSeries_differentiable (slack A) h).comp A hs

theorem actual_sign_differentiable (A:Op n) (h:‖slack A‖<1) :
    DifferentiableAt ℝ (polarity (n:=n)) A := by
  unfold polarity
  have h1 : DifferentiableAt ℝ (fun B:Op n=>(1/16:ℝ)•B) A := by fun_prop
  exact h1.mul (actual_rsEval_differentiable A h)

theorem actual_projector_differentiable (A:Op n) (h:‖slack A‖<1) :
    DifferentiableAt ℝ (projector (n:=n)) A := by
  unfold projector
  exact ((differentiableAt_const (1:Op n)).add (actual_sign_differentiable A h)).const_smul (1/2:ℝ)

variable {N:ℕ+}

/-- Exact H-level decomposition of the already reviewed actual heat
operators; these maps are literally the owner real-series definitions. -/
def absFromH (A:FieldOp N) : FieldOp N := A*polarity A
def heatFromH (u:ℝ) (A:FieldOp N) : FieldOp N := exp ((-2*u:ℝ)•absFromH A)
def creatorFromH (u:ℝ) (A:FieldOp N) : FieldOp N :=
  (1-projector A)*heatFromH u A*pairingJ
def removerFromH (u:ℝ) (A:FieldOp N) : FieldOp N :=
  star (projector A*heatFromH u A*pairingJ)

theorem absFromH_differentiable (A:FieldOp N) (h:‖slack A‖<1) :
    DifferentiableAt ℝ absFromH A := by
  unfold absFromH
  exact differentiableAt_id.mul (actual_sign_differentiable A h)

theorem heatFromH_differentiable (u:ℝ) (A:FieldOp N) (h:‖slack A‖<1) :
    DifferentiableAt ℝ (heatFromH u) A := by
  unfold heatFromH
  have h1 := (absFromH_differentiable A h).const_smul (-2*u:ℝ)
  exact ((NormedSpace.exp_analytic (𝕂:=ℝ) ((-2*u:ℝ)•absFromH A)).differentiableAt).comp A h1

theorem creatorFromH_differentiable (u:ℝ) (A:FieldOp N) (h:‖slack A‖<1) :
    DifferentiableAt ℝ (creatorFromH u) A := by
  unfold creatorFromH
  exact (((differentiableAt_const (1:FieldOp N)).sub (actual_projector_differentiable A h)).mul
    (heatFromH_differentiable u A h)).mul (differentiableAt_const (pairingJ (N:=N)))

theorem removerFromH_differentiable (u:ℝ) (A:FieldOp N) (h:‖slack A‖<1) :
    DifferentiableAt ℝ (removerFromH u) A := by
  unfold removerFromH
  exact (((actual_projector_differentiable A h).mul (heatFromH_differentiable u A h)).mul
    (differentiableAt_const (pairingJ (N:=N)))).star

theorem creatorFromH_exact (cut:Paper.Lattice N) (U:GaugeField N) (u:ℝ) :
    creatorFromH u (actualH cut U)=creationTensor cut U u := rfl

theorem removerFromH_exact (cut:Paper.Lattice N) (U:GaugeField N) (u:ℝ) :
    removerFromH u (actualH cut U)=removalTensor cut U u := rfl

theorem actual_regular_slack (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) :
    ‖slack (actualH cut U)‖<1 := (actual_safe cut U h).good.trans_lt rho_lt

#print axioms rsSeries_differentiable
#print axioms actual_rsEval_differentiable
#print axioms actual_projector_differentiable
#print axioms absFromH_differentiable
#print axioms heatFromH_differentiable
#print axioms creatorFromH_differentiable
#print axioms removerFromH_differentiable
#print axioms creatorFromH_exact
#print axioms removerFromH_exact
end Step18Aux.LocalHeat.Arc
