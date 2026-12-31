import VacuumShare.Auxiliary

/-! A common pair of holomorphic limits carries the finite real share integral before any coupling-dependent thinning. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon.Family

namespace VacuumShare

variable {X : Model} {D P : ℕ → ℕ → ℂ → ℂ} {c : ℕ → ℕ}

def detected (Y : Model) : Prop :=
  ∃ η > (0:ℝ), ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    η ≤ ∫ x in coreWindow Y, 1 - Y.rat i N x

theorem continuous_ratio (g : RealData X) (i N : ℕ) :
    ContinuousOn (fun x => 1-X.rat i N x) (coreWindow X) := by
  obtain ⟨_,b⟩ := g.size
  obtain ⟨a,p,_⟩ := b i N
  have into : MapsTo (fun x : ℝ => (x : ℂ)) (coreWindow X) (Metric.ball 0 X.R) :=
    fun _ hx => real_inside g (real_core_sub g hx)
  have v := Complex.continuous_re.comp_continuousOn
    (p.continuousOn.comp Complex.continuous_ofReal.continuousOn into)
  have u := Complex.continuous_re.comp_continuousOn
    (a.continuousOn.comp Complex.continuous_ofReal.continuousOn into)
  refine continuousOn_const.sub ((v.div u ?_).congr ?_)
  · exact fun x hx => (g.real _ _ x (real_core_sub g hx)).2.1.ne'
  · exact fun x hx => g.ratio _ _ x (real_core_sub g hx)

theorem balanced_unit (g : Frame X) (i N : ℕ) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) :
    ‖1-(sharePair X).rat i N x‖ ≤ 1 := by
  have p := raw_nonneg i N g hx
  change ‖1-damp (X.rat i N x)‖ ≤ 1
  rw [complement p,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_self zero_le_one (le_add_of_nonneg_right p)

theorem average (g : Frame X) (u : RealData (sharePair X))
    (s : PairLimit (sharePair X) c D P) (hc : StrictMono c) (i : ℕ) :
    IntegrableOn (fun x => 1-share D P i x) (coreWindow (sharePair X)) ∧
    Tendsto (fun n => ∫ x in coreWindow (sharePair X), 1-(sharePair X).rat i (c n) x)
      atTop (𝓝 (∫ x in coreWindow (sharePair X), 1-share D P i x)) := by
  let Y := sharePair X
  letI : IsFiniteMeasure (volume.restrict (coreWindow Y)) := by unfold coreWindow; infer_instance
  have h := fun n => (continuous_ratio u i (c n)).aestronglyMeasurable (μ := volume)
    (show MeasurableSet (coreWindow Y) from measurableSet_Icc)
  have b : ∀ n, ∀ᵐ x ∂volume.restrict (coreWindow Y), ‖1-Y.rat i (c n) x‖ ≤ 1 :=
    fun n => (ae_restrict_mem measurableSet_Icc).mono fun _ hx => balanced_unit g i _ (real_core_sub u hx)
  have t := ae_restrict_of_ae_restrict_of_subset (real_core_sub u) (seen_ae u s hc i)
  have l : ∀ᵐ x ∂volume.restrict (coreWindow Y), Tendsto (fun n => 1-Y.rat i (c n) x)
      atTop (𝓝 (1-share D P i x)) := t.mono fun _ hx => tendsto_const_nhds.sub hx.2.ratio
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop h l) 1 ?_,
    tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1:ℝ)) h (integrable_const _) b l⟩
  filter_upwards [t] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.2.upper)]
  exact sub_le_self _ hx.2.pos.le

end VacuumShare

#print axioms VacuumShare.continuous_ratio
#print axioms VacuumShare.balanced_unit
#print axioms VacuumShare.average
