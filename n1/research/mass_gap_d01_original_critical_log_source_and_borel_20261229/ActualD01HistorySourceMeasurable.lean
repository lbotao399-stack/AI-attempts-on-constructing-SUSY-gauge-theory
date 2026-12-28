import XuGap.ActualD01PositiveBorelMask
import XuGap.ActualD01HistoryHighBound
namespace XuGap.ActualD01HistorySourceMeasurable
noncomputable section
open scoped Matrix ComplexOrder
open MeasureTheory ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1GaugeContinuityU01
open ActualU1AdmittedPolarityU01 ActualD01HistoryWindow ActualD01CollarEnergyExtension ActualD01JointBorelMask ActualD01PositiveBorelMask
open ActualD01PhysicalWindowSplit ActualD01SpectralProjection ActualD01PhysicalRowNorm ActualD01HistoryHighBound
variable (r:ActualU1FiniteRegulator)
variable {Ω:Type*} [MeasurableSpace Ω]
variable (h:HaarHistory r (Ω:=Ω))
/-- Continuous finite polynomial extension on simultaneous actual link/row arguments. -/
def sourceDensityExtension (k:ℕ) (x:r.gaugeConfig×(Fin k → r.slots → ℂ)):ℂ:=
  (gaugeDensity r.beta x.1:ℂ)*orderedWord (slotCount r.geometry.n) k
    (orderedMatrix (majoranaExtension x.1 masslessTuning))
    (fun j i=>x.2 j ((slotOrder r.geometry.n).symm i))/actualU1VacuumDenominator r
theorem source_density_extension_continuous (k:ℕ):
    Continuous (sourceDensityExtension r k) := by
  let A:=fun x:r.gaugeConfig×(Fin k → r.slots → ℂ)=>orderedMatrix (majoranaExtension x.1 masslessTuning)
  let F:=fun x:r.gaugeConfig×(Fin k → r.slots → ℂ)=>fun j i=>x.2 j ((slotOrder r.geometry.n).symm i)
  have hA:Continuous A:=by
    apply continuous_matrix
    intro i j
    exact (continuous_apply _).comp ((continuous_apply _).comp ((majoranaExtension_continuous _).comp continuous_fst))
  have hF:Continuous F:=by
    apply continuous_pi
    intro j
    apply continuous_pi
    intro i
    exact (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
  unfold sourceDensityExtension
  exact ((Complex.continuous_ofReal.comp ((gaugeDensity_continuous r.beta).comp continuous_fst)).mul
    (orderedWord_continuous _ _ A F hA hF)).div_const _
theorem source_density_extension_eq (k:ℕ) (U:r.gaugeConfig) (f:Fin k → r.slots → ℂ):
    sourceDensityExtension r k (U,f)=
      (gaugeDensity r.beta U:ℂ)*fieldWord U masslessTuning k f/actualU1VacuumDenominator r := by
  unfold sourceDensityExtension
  by_cases ha:gaugeDensity r.beta U=0
  · simp [ha]
  · rw [majoranaExtension_eq_actual r.beta masslessTuning U (actual_slack_admitted r.beta U ha)]
    rfl
theorem history_density_measurable (k:ℕ) (rows:Ω → Fin k → r.slots → ℂ)
    (hr:Measurable rows):Measurable (historyDensity r h k rows) := by
  have he:historyDensity r h k rows=fun ω=>sourceDensityExtension r k (h.links ω,rows ω):=by
    funext ω
    exact (source_density_extension_eq r k (h.links ω) (rows ω)).symm
  rw [he]
  exact (source_density_extension_continuous r k).measurable.comp (h.measurable_links.prodMk hr)
/-- Finite-stage integrability of any bounded measurable ordered row family,
using the continuous original weighted polynomial on a compact joint link/row set.
The bound is finite at this cutoff, not uniform as n grows. -/
theorem bounded_history_density_integrable (k:ℕ) (rows:Ω → Fin k → r.slots → ℂ)
    (hr:Measurable rows) (B:ℝ) (hB:∀ ω,‖rows ω‖≤B):
    Integrable (historyDensity r h k rows) h.law := by
  let K:Set (r.gaugeConfig×(Fin k → r.slots → ℂ)):=Set.univ×ˢMetric.closedBall 0 B
  have hK:IsCompact K:=isCompact_univ.prod (isCompact_closedBall _ _)
  have hC:Continuous (fun x=>‖sourceDensityExtension r k x‖):=(source_density_extension_continuous r k).norm
  obtain ⟨M,hM⟩:=hK.bddAbove_image hC.continuousOn
  letI :IsProbabilityMeasure h.law:=by
    constructor
    have he:=congrArg (fun μ:Measure r.gaugeConfig=>μ Set.univ) h.haar_marginal
    change (Measure.map h.links h.law) Set.univ = (linkMeasure r.geometry.n) Set.univ at he
    rw [Measure.map_apply h.measurable_links MeasurableSet.univ,Set.preimage_univ] at he
    simpa [linkMeasure] using he
  have hm:=history_density_measurable r h k rows hr
  apply (integrable_const M).mono' hm.aestronglyMeasurable
  filter_upwards [] with ω
  have hx:(h.links ω,rows ω)∈K:=by
    exact ⟨Set.mem_univ _,by simpa [Metric.mem_closedBall,dist_zero_right] using hB ω⟩
  have hb:=hM (Set.mem_image_of_mem _ hx)
  change ‖sourceDensityExtension r k (h.links ω,rows ω)‖≤M at hb
  rw [source_density_extension_eq] at hb
  exact hb
theorem history_density_support_eq (k:ℕ) (f g:Ω → Fin k → r.slots → ℂ)
    (he:∀ ω,gaugeDensity r.beta (h.links ω)≠0 → f ω=g ω):
    historyDensity r h k f=historyDensity r h k g := by
  funext ω
  unfold historyDensity
  by_cases ha:gaugeDensity r.beta (h.links ω)=0
  · simp [ha]
  · rw [he ω ha]
/-- Measurable row multiplication by a measurable finite matrix. -/
theorem measurable_vecmul (f:Ω → r.slots → ℂ) (E:Ω → Op r.geometry.n)
    (hf:Measurable f) (hE:Measurable E):Measurable (fun ω=>f ω ᵥ* E ω) := by
  apply measurable_pi_lambda
  intro i
  unfold Matrix.vecMul dotProduct
  apply Finset.measurable_sum
  intro j hj
  have hc:Continuous (fun A:Op r.geometry.n=>A j i):=(continuous_apply i).comp (continuous_apply j)
  exact ((measurable_pi_apply j).comp hf).mul (hc.measurable.comp hE)
#print axioms source_density_extension_continuous
#print axioms source_density_extension_eq
#print axioms history_density_measurable
#print axioms bounded_history_density_integrable
#print axioms history_density_support_eq
#print axioms measurable_vecmul
end
end XuGap.ActualD01HistorySourceMeasurable
