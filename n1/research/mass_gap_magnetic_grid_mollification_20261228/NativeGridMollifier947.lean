import XuGap.NativeGridPeriodicLp947
namespace XuGap.NativeGridMollifier947
noncomputable section
open MeasureTheory Set
open scoped ENNReal Convolution
open XuGap.NativeGridCells947 XuGap.NativeGridPeriodicLp947 XuGap.NativeGridShift947

def smoothingBump (ell:ℝ) (he:0<ell) : ContDiffBump (fun _:Fin 4=>ell/2 : Position) :=
  ⟨ell/8,ell/4,by positivity,by linarith⟩

def smoothingDensity (ell:ℝ) (he:0<ell) : Position→ℝ :=
  (smoothingBump ell he).normed volume

def smoothingMeasure (ell:ℝ) (he:0<ell) : Measure Position :=
  volume.withDensity (fun w=>ENNReal.ofReal (smoothingDensity ell he w))

theorem smoothingDensity_nonneg (ell:ℝ) (he:0<ell) (w:Position) : 0≤smoothingDensity ell he w :=
  (smoothingBump ell he).nonneg_normed w

theorem smoothingDensity_contDiff (ell:ℝ) (he:0<ell) (k:ℕ∞) :
    ContDiff ℝ k (smoothingDensity ell he) := (smoothingBump ell he).contDiff_normed

theorem smoothingDensity_compact (ell:ℝ) (he:0<ell) : HasCompactSupport (smoothingDensity ell he) :=
  (smoothingBump ell he).hasCompactSupport_normed

theorem smoothingMeasure_probability (ell:ℝ) (he:0<ell) : IsProbabilityMeasure (smoothingMeasure ell he) := by
  constructor
  unfold smoothingMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hi : Integrable (smoothingDensity ell he) volume := (smoothingBump ell he).integrable_normed
  rw [←ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (smoothingDensity_nonneg ell he))]
  rw [show (∫ w,smoothingDensity ell he w)=1 from (smoothingBump ell he).integral_normed]
  simp

/-- One-sided, smooth, normalized bump on the actual physical four
coordinates; support strictly in [0,ell]^4. -/
theorem smoothingDensity_support (ell:ℝ) (he:0<ell) (w:Position) (hw:smoothingDensity ell he w≠0) :
    (∀ i,0≤w i) ∧ ‖w‖≤ell := by
  have hmem : w∈Function.support (smoothingDensity ell he) := hw
  change w∈Function.support ((smoothingBump ell he).normed volume) at hmem
  rw [(smoothingBump ell he).support_normed_eq] at hmem
  have hh : ‖w-(fun _:Fin 4=>ell/2 : Position)‖≤ell/4 := by
    exact le_of_lt (Metric.mem_ball.mp hmem)
  have hi (i:Fin 4) : |w i-ell/2|≤ell/4 := by
    exact (pi_norm_le_iff_of_nonneg (by positivity : 0≤ell/4)).mp hh i
  refine ⟨fun i=>by have h:=abs_le.mp (hi i); linarith [h.1],?_⟩
  rw [pi_norm_le_iff_of_nonneg he.le]
  intro i
  rw [Real.norm_eq_abs]
  have h:=abs_le.mp (hi i)
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

theorem smoothingMeasure_ae_support (ell:ℝ) (he:0<ell) :
    ∀ᵐ w ∂smoothingMeasure ell he,(∀ i,0≤w i) ∧ ‖w‖≤ell := by
  rw [smoothingMeasure,ae_withDensity_iff ((smoothingDensity_contDiff ell he 0).continuous.measurable.ennreal_ofReal)]
  filter_upwards with w hw
  apply smoothingDensity_support ell he w
  intro h; simp [h] at hw

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem periodicStep_locallyIntegrable (n:ℕ) (hn:0<n) (v:Site n→E) :
    LocallyIntegrable (periodicStep n hn v) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  letI : IsFiniteMeasure ((volume:Measure Position).restrict K) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hK.measure_lt_top⟩
  exact (MemLp.of_bound (periodicStep_measurable n hn v).aestronglyMeasurable _
    (Filter.Eventually.of_forall (periodicStep_bound n hn v)) : MemLp _ 1 (volume.restrict K)).integrable (by norm_num)

def smoothStep (n:ℕ) (hn:0<n) (v:Site n→E) (ell:ℝ) (he:0<ell) (x:Position) : E :=
  ∫ w,periodicStep n hn v (x+w) ∂smoothingMeasure ell he

omit [CompleteSpace E] in
theorem smoothStep_contDiff (n:ℕ) (hn:0<n) (v:Site n→E) (ell:ℝ) (he:0<ell) :
    ContDiff ℝ 2 (smoothStep n hn v ell he) := by
  let ρ := fun w:Position=>smoothingDensity ell he (-w)
  have hρ : ContDiff ℝ 2 ρ := (smoothingDensity_contDiff ell he 2).comp contDiff_neg
  have hc : HasCompactSupport ρ := (smoothingDensity_compact ell he).comp_homeomorph (Homeomorph.neg Position)
  have hconv := hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ (periodicStep_locallyIntegrable n hn v)
  convert hconv using 1
  funext x
  unfold smoothStep smoothingMeasure
  rw [integral_withDensity_eq_integral_toReal_smul ((smoothingDensity_contDiff ell he 0).continuous.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (smoothingDensity_nonneg ell he _)]
  rw [MeasureTheory.convolution_def]
  change (∫ w,smoothingDensity ell he w • periodicStep n hn v (x+w))=
      ∫ w,smoothingDensity ell he (-w) • periodicStep n hn v (x-w)
  simpa only [sub_eq_add_neg] using (integral_neg_eq_self (f:=fun w:Position=>smoothingDensity ell he w • periodicStep n hn v (x+w)) volume).symm

end
end XuGap.NativeGridMollifier947
#print axioms XuGap.NativeGridMollifier947.smoothingDensity_nonneg
#print axioms XuGap.NativeGridMollifier947.smoothingDensity_contDiff
#print axioms XuGap.NativeGridMollifier947.smoothingDensity_compact
#print axioms XuGap.NativeGridMollifier947.smoothingMeasure_probability
#print axioms XuGap.NativeGridMollifier947.smoothingDensity_support
#print axioms XuGap.NativeGridMollifier947.smoothingMeasure_ae_support
#print axioms XuGap.NativeGridMollifier947.periodicStep_locallyIntegrable
#print axioms XuGap.NativeGridMollifier947.smoothStep_contDiff
