import PressureRatio.Example

/-! The same cutoff-independent relative comparison is visible at exponential weight in both model volumes. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

theorem detection {t : ℝ} (h : 0 ≤ t) :
    detected (panel (exampleRow t) (exponential t)) := by
  have w : coreWindow (panel (exampleRow t) (exponential t)) = Icc (1:ℝ) 3 := by
    norm_num [coreWindow,panel,sharePair,tilt,exampleRow]
  let a := 1/(1+Real.exp 1)
  refine ⟨(3-1)*a,by unfold a; positivity,Eventually.of_forall fun i =>
    Eventually.of_forall fun N => ?_⟩
  rw [w]
  let f (x : ℝ) := Real.exp (-(t * Real.exp i)) * Real.exp (1 + t * Real.exp ((i:ℝ)-x))
  have m (x : ℝ) : 1-(panel (exampleRow t) (exponential t)).rat i N x = 1/(1+f x) := by
    have r : (panel (exampleRow t) (exponential t)).rat i N x = VacuumShare.damp (f x) := by
      simp only [panel,sharePair,Model.rat,tilt,comp_apply,exponential,exampleRow,
        Complex.sub_re,Complex.ofReal_re,Complex.natCast_re,neg_sub,f]
    exact (congrArg (fun y => 1-y) r).trans (VacuumShare.complement (by unfold f; positivity))
  simp_rw [m]
  have k : Continuous f := by unfold f; fun_prop
  have j : Continuous (fun x => 1/(1+f x)) :=
    continuous_const.div (continuous_const.add k) fun x => by unfold f; positivity
  have lower (x : ℝ) (hx : x ∈ Icc (1:ℝ) 3) : a ≤ 1/(1+f x) := by
    refine div_le_div_of_nonneg_left zero_le_one (by unfold f; positivity) (add_le_add_left ?_ _)
    unfold f
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show (i:ℝ)-x ≤ i by linarith [hx.1])) h]
  have l := setIntegral_mono_on (continuousOn_const.integrableOn_Icc (μ := volume))
    j.continuousOn.integrableOn_Icc measurableSet_Icc lower
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc] at l
  simpa using l

theorem light_larger : Light larger.V (exponential 1) := by
  refine ⟨fun _ => Real.exp_pos _,fun i => Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)),?_⟩
  have w : Tendsto (fun i : ℕ => Real.exp i) atTop atTop :=
    Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  apply w.inv_tendsto_atTop.congr
  intro i
  simp only [exponential,larger,Real.log_exp,neg_neg,one_mul]
  field_simp
  ring

end PressureRatio

#print axioms PressureRatio.detection
#print axioms PressureRatio.light_larger
