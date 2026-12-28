import XuGap.ActualD01HistoryWindow
import XuGap.ActualD01PhysicalHighBound
namespace XuGap.ActualD01HistoryHighBound
noncomputable section
open scoped Matrix ENNReal
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01PhysicalWindowSplit
open ActualD01HistoryWindow ActualD01PhysicalHighBound ActualD01PhysicalRowNorm ActualD01SingularOpposite
open ActualD01PhysicalHeightDensity ActualU2VacuumLaw
open XuGap.OriginalMeasure
variable (r:ActualU1FiniteRegulator)
variable {Ω:Type*} [MeasurableSpace Ω]
variable (h:HaarHistory r (Ω:=Ω))
/-- The original vacuum weight on the same Haar history, not a second normalization. -/
def liftedVacuumDensity (ω:Ω):ℝ := originalVacuumDensity r (h.links ω)
theorem lifted_vacuum_nonnegative (ω:Ω):0≤liftedVacuumDensity r h ω :=
  originalVacuumDensity_nonneg _ _
theorem lifted_vacuum_integrable : Integrable (liftedVacuumDensity r h) h.law := by
  have hi:Integrable (originalVacuumDensity r) (Measure.map h.links h.law):=by
    rw [h.haar_marginal]; exact originalVacuumDensity_integrable r
  exact hi.comp_measurable h.measurable_links
theorem lifted_vacuum_integral_one : (∫ ω,liftedVacuumDensity r h ω ∂h.law)=1 := by
  have hi:Integrable (originalVacuumDensity r) (Measure.map h.links h.law):=by
    rw [h.haar_marginal]; exact originalVacuumDensity_integrable r
  unfold liftedVacuumDensity
  rw [←integral_map h.measurable_links.aemeasurable hi.aestronglyMeasurable,h.haar_marginal]
  exact originalVacuumDensity_integral_one r
def liftedVacuumLaw:Measure Ω :=
  h.law.withDensity (fun ω=>ENNReal.ofReal (liftedVacuumDensity r h ω))
/-- The original p0 probability is exactly the fine-link marginal of the weighted joint history. -/
theorem lifted_vacuum_marginal :
    Measure.map h.links (liftedVacuumLaw r h)=originalVacuumLaw r := by
  have hi:Integrable (originalVacuumDensity r) (Measure.map h.links h.law):=by
    rw [h.haar_marginal]; exact originalVacuumDensity_integrable r
  ext S hS
  rw [Measure.map_apply h.measurable_links hS,liftedVacuumLaw,originalVacuumLaw,
    withDensity_apply _ (h.measurable_links hS),withDensity_apply _ hS,
    ←lintegral_indicator (h.measurable_links hS),←lintegral_indicator hS,
    ←h.haar_marginal,lintegral_map' (hi.aemeasurable.ennreal_ofReal.indicator hS) h.measurable_links.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [] with ω
  by_cases hs:h.links ω∈S
  · simp [liftedVacuumDensity,Set.indicator_of_mem,Set.mem_preimage,hs]
  · simp [Set.indicator_of_not_mem,Set.mem_preimage,hs]
/-- Actual high-projected opposite two-row coefficient on the same history.
No low inverse control or stochastic independence assumption. -/
theorem history_high_density_bound (q:ℝ) (hq:0<q) (f g:Ω → r.slots → ℂ)
    (hf:∀ ω,f ω ᵥ* chir=f ω) (hg:∀ ω,g ω ᵥ* chir= -g ω)
    (ω:Ω):
    ‖historyDensity r h 2 (highRows r h q f g) ω‖≤
      liftedVacuumDensity r h ω*(q⁻¹*‖rowEuc (f ω)‖*‖rowEuc (g ω)‖) := by
  let U:=h.links ω
  by_cases ha:gaugeDensity r.beta U=0
  · simp [historyDensity,highRows,liftedVacuumDensity,originalVacuumDensity,U,ha]
  by_cases hd:IsUnit (overlap U)
  · have hb:=original_regular_high_word_bound r.beta U ha hd q hq (f ω) (g ω)
    have hv:‖vacuum U masslessTuning‖=(vacuum U masslessTuning).re:=by
      have hr:(vacuum U masslessTuning)=((vacuum U masslessTuning).re:ℂ):=
        (Complex.conj_eq_iff_re.mp (vacuum_real r.beta U _ r.geometry.even ha)).symm
      calc
        _=‖((vacuum U masslessTuning).re:ℂ)‖:=congrArg norm hr
        _=_:=by
          rw [Complex.norm_real,Real.norm_eq_abs]
          exact abs_of_nonneg (vacuum_nonnegative r.beta U r.geometry.even ha _ le_rfl)
    have hw:gaugeDensity r.beta U≥0:=density_nonneg _ _
    have hp:0<partition r:=partition_pos r
    unfold historyDensity highRows liftedVacuumDensity
    change ‖(gaugeDensity r.beta U:ℂ)*fieldWord U masslessTuning 2 ![f ω ᵥ*highProjection U q,g ω]/actualU1VacuumDenominator r‖≤_
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,actual_partition,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,original_vacuum_density_weight]
    change (gaugeDensity r.beta U*‖fieldWord U masslessTuning 2 ![f ω ᵥ*highProjection U q,g ω]‖)/partition r≤_
    rw [hv] at hb
    calc
      _≤gaugeDensity r.beta U*((vacuum U masslessTuning).re*
        (q⁻¹*‖rowEuc (f ω)‖*‖rowEuc (g ω)‖))/partition r:=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hw) hp.le
      _=_:=by unfold weight; ring
  · have hunit:¬IsUnit (r.actualD U):=by simpa [fixed_massless_literal] using hd
    have hz:=singular_opposite_original_word_zero r U ha hunit (f ω ᵥ*highProjection U q) (g ω)
      (high_plus_chir r.beta U ha q (f ω) (hf ω)) (hg ω)
    unfold historyDensity highRows
    change ‖(gaugeDensity r.beta U:ℂ)*fieldWord U masslessTuning 2 ![f ω ᵥ*highProjection U q,g ω]/actualU1VacuumDenominator r‖≤_
    rw [hz,mul_zero,zero_div,norm_zero]
    exact mul_nonneg (lifted_vacuum_nonnegative r h ω) (mul_nonneg (mul_nonneg (inv_nonneg.mpr hq.le) (norm_nonneg _)) (norm_nonneg _))
/-- Pointwise row bounds on the actual comparison records pay the high part at the physical cutoff
q=a*b with no inverse moment of the remaining spectral tail. -/
theorem actual_history_high_comparison (a b c d:ℝ) (ha:0<a) (hb:0<b) (hc:0≤c) (hd:0≤d)
    (f g:Ω → r.slots → ℂ) (hf:∀ ω,f ω ᵥ* chir=f ω) (hg:∀ ω,g ω ᵥ* chir= -g ω)
    (hF:∀ ω,‖rowEuc (f ω)‖≤Real.sqrt a*c)
    (hG:∀ ω,‖rowEuc (g ω)‖≤Real.sqrt a*d)
    (hm:AEStronglyMeasurable (historyDensity r h 2 (highRows r h (a*b) f g)) h.law):
    (∫ ω,‖historyDensity r h 2 (highRows r h (a*b) f g) ω‖ ∂h.law)≤c*d/b := by
  let C:=c*d/b
  have hC:0≤C:=div_nonneg (mul_nonneg hc hd) hb.le
  have hi:Integrable (fun ω=>C*liftedVacuumDensity r h ω) h.law:=(lifted_vacuum_integrable r h).const_mul _
  have hle:∀ ω,‖historyDensity r h 2 (highRows r h (a*b) f g) ω‖≤C*liftedVacuumDensity r h ω:=by
    intro ω
    apply (history_high_density_bound r h _ (mul_pos ha hb) f g hf hg ω).trans
    have h0:0≤liftedVacuumDensity r h ω:=lifted_vacuum_nonnegative r h ω
    have hq:0≤(a*b)⁻¹:=inv_nonneg.mpr (mul_nonneg ha.le hb.le)
    calc
      _≤liftedVacuumDensity r h ω*((a*b)⁻¹*(Real.sqrt a*c)*(Real.sqrt a*d)):=by
        apply mul_le_mul_of_nonneg_left _ h0
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hF ω) hq) (hG ω) (norm_nonneg _) (mul_nonneg hq (mul_nonneg (Real.sqrt_nonneg _) hc))
      _=_:=by
        have hs:Real.sqrt a*Real.sqrt a=a:=Real.mul_self_sqrt ha.le
        unfold C
        rw [show (a*b)⁻¹*(Real.sqrt a*c)*(Real.sqrt a*d)=(a*b)⁻¹*c*d*(Real.sqrt a*Real.sqrt a) by ring,hs]
        field_simp
        ring
  have hfi:Integrable (fun ω=>‖historyDensity r h 2 (highRows r h (a*b) f g) ω‖) h.law:=by
    apply hi.mono' hm.norm
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hle ω
  calc
    _≤∫ ω,C*liftedVacuumDensity r h ω ∂h.law:=integral_mono hfi hi hle
    _=_:=by rw [integral_const_mul,lifted_vacuum_integral_one,mul_one]
#print axioms lifted_vacuum_nonnegative
#print axioms lifted_vacuum_integrable
#print axioms lifted_vacuum_integral_one
#print axioms lifted_vacuum_marginal
#print axioms history_high_density_bound
#print axioms actual_history_high_comparison
end
end XuGap.ActualD01HistoryHighBound
