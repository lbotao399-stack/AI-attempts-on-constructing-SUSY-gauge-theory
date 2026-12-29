import ResidualLaw.SeaDifference

/-! Equicontinuity of the original normalized densities at a fixed
regulator over all link fields and an entire ball of ordered rows. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
  ActualU1GaugeContinuityU01
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900

variable (r : ActualU1FiniteRegulator)
local notation "Z" => denominator (n:=r.geometry.n) r.beta
local notation "μ" => linkMeasure r.geometry.n

variable {k : ℕ}
local notation "Rows" => Fin k → r.slots → ℂ

def sea_density (t : ℝ) (U : r.gaugeConfig) (f : Rows) : ℂ :=
  (gaugeDensity r.beta U : ℂ) * fieldWord U t k f / Z t

theorem sea_density_continuous {X : Type} [TopologicalSpace X]
    (t : X → ℝ) (u : X → r.gaugeConfig) (f : X → Rows)
    (ht : Continuous t) (hu : Continuous u) (hf : Continuous f)
    {x : X} (hx : t x = 0) :
    ContinuousAt (fun z => sea_density r (t z) (u z) (f z)) x := by
  let A := fun z => orderedMatrix (majoranaExtension (u z) (t z))
  let G := fun z j i => f z j ((slotOrder r.geometry.n).symm i)
  have ha : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply _).comp ((continuous_apply _).comp
      (sea_matrix_continuous.comp (ht.prodMk hu)))
  have hg : Continuous G := by
    refine continuous_pi fun _ => continuous_pi fun _ => ?_
    exact (continuous_apply _).comp ((continuous_apply _).comp hf)
  have hn : Continuous (fun z => (gaugeDensity r.beta (u z) : ℂ) *
      fieldWord (u z) (t z) k (f z)) := by
    refine ((Complex.continuous_ofReal.comp ((gaugeDensity_continuous r.beta).comp
      hu)).mul (orderedWord_continuous _ _ A G ha hg)).congr ?_
    intro z
    by_cases h : gaugeDensity r.beta (u z) = 0
    · simp [h]
    · simp only [Function.comp_apply,fieldWord,A,G,majoranaExtension_eq_actual r.beta (t z) (u z)
        (actual_slack_admitted r.beta (u z) h)]
  exact hn.continuousAt.div ((sea_denominator_continuous r).comp ht).continuousAt
    (by rw [hx]; exact sea_nonzero r le_rfl zero_le_one)

theorem sea_uniform (k : ℕ) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℝ), |t| < δ → ∀ U : r.gaugeConfig, ∀ f g : Fin k → r.slots → ℂ,
      ‖f‖ ≤ K → ‖g - f‖ < δ →
      ‖sea_density r t U g - sea_density r 0 U f‖ < ε := by
  let D := ℝ × (Fin k → r.slots → ℂ)
  let Y := r.gaugeConfig × (Fin k → r.slots → ℂ)
  have compact : IsCompact ((univ : Set r.gaugeConfig) ×ˢ
      Metric.closedBall (0 : Fin k → r.slots → ℂ) K) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  let p := fun (d : D) (y : Y) =>
    ‖sea_density r d.1 y.1 (y.2 + d.2) - sea_density r 0 y.1 y.2‖ < ε
  have good : ∀ᶠ d : D in 𝓝 0, ∀ y ∈ (univ : Set r.gaugeConfig) ×ˢ
      Metric.closedBall (0 : Fin k → r.slots → ℂ) K, p d y := by
    apply compact.eventually_forall_of_forall_eventually
    intro y _
    have c := sea_density_continuous r (fun z : D × Y => z.1.1) (fun z => z.2.1)
      (fun z => z.2.2 + z.1.2) (continuous_fst.comp continuous_fst)
      (continuous_fst.comp continuous_snd) ((continuous_snd.comp continuous_snd).add
      (continuous_snd.comp continuous_fst)) (x := (0,y)) rfl
    have b := sea_density_continuous r (fun _ : D × Y => 0) (fun z => z.2.1)
      (fun z => z.2.2) continuous_const (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd) (x := (0,y)) rfl
    apply ((c.sub b).norm.eventually (gt_mem_nhds _))
    simpa using he
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp good
  refine ⟨δ,hδ,fun t ht U f g hf hg => ?_⟩
  have d : dist ((t,g - f) : D) 0 < δ := by
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_lt ht hg
  have h := hd d (U,f) ⟨trivial,by simpa [Metric.mem_closedBall] using hf⟩
  simpa [p] using h

#print axioms XuGap.sea_density
#print axioms XuGap.sea_density_continuous
#print axioms XuGap.sea_uniform
end XuGap
