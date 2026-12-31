import ChargeLimit.AnomalyCorrelation

/-! Extend the vector equation from compact tests and then center.
The scalar massless equation includes the vacuum subtraction. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}
open Ordered

lemma upper_wave (W : IsWightman R) (A : Supersymmetry R) (h : conserved R 0 1)
    (g : Test) : ∑ i, metric i • applied W (d i (d i g)) = 0 := by
  let F := fun f : Test => ∑ i, metric i • applied W (d i (d i f))
  have hc : Continuous F :=
    continuous_finsetSum _ fun i _ => continuous_const.smul
      ((applied W).continuous.comp ((d_cont i).comp (d_cont i)))
  have ht := (hc.tendsto g).comp (cut_tendsto g)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (massless (base W) A h (g:=cut n g)
      ((isCompact_closedBall (0:X) _).of_isClosed_subset
        (isClosed_tsupport _) (cut_support n g))).symm))

lemma centered_wave (W : IsWightman R) (A : Supersymmetry R) (h : conserved R 0 1)
    (g : Test) : ∑ i, metric i • fluctuation W (d i (d i g)) = 0 := by
  let V : R.H →L[ℂ] R.H := ContinuousLinearMap.id ℂ _ -
    (innerSL ℂ R.vacuum).smulRight R.vacuum
  have he := congrArg V (upper_wave W A h g)
  simp only [map_sum,← Complex.coe_smul,map_smul,map_zero] at he
  simp only [← Complex.coe_smul]
  exact he

theorem wave (W : IsWightman R) (A : Supersymmetry R) (h : conserved R 0 1) :
    Wave (corr W) := by
  unfold Wave
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro g
  have he := congrArg (fun v => ⟪fluctuation W f,v⟫_ℂ) (centered_wave W A h g)
  simp only [inner_sum,← Complex.coe_smul,inner_smul_right,inner_zero_right] at he
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,← Complex.coe_smul]
  exact he

end ChargeLimit.Anomaly
