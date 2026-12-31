import ChargeLimit.HaarReduce

/-! An exact change of variables for observables with the original
integrability. The extra background links are integrated against
probability Haar. No determinant, Jacobian or normalization is lost. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

variable {N : ℕ+}

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem disintegrate {g : GaugeField (N*2) → Y} (hg : Integrable g (gaugeMeasure (N*2))) :
    (∫ U, g U ∂gaugeMeasure (N*2)) =
      ∫ X, (∫ U, g (rebuild U X) ∂gaugeMeasure (N*2)) ∂product N := by
  let T := fun p : GaugeField (N*2) × Retained N => rebuild p.1 p.2
  let μ := (gaugeMeasure (N*2)).prod (product N)
  have ht : MeasurePreserving T μ (gaugeMeasure (N*2)) := rebuild_law N
  have hm : AEStronglyMeasurable g (Measure.map T μ) :=
    ht.map_eq.symm ▸ hg.aestronglyMeasurable
  calc
    _ = ∫ U, g U ∂Measure.map T μ := by rw [ht.map_eq]
    _ = ∫ p, (g ∘ T) p ∂μ := integral_map ht.measurable.aemeasurable hm
    _ = _ := integral_prod_symm _ (ht.integrable_comp_of_integrable hg)

def marginal (g : GaugeField (N*2) → ℝ) (X : Retained N) : ℝ :=
  ∫ U, g (rebuild U X) ∂gaugeMeasure (N*2)

lemma flip_cont [TopologicalSpace E] [TopologicalSpace D] {f : E → D → E} {g : E → ℝ}
    (hf : Continuous (fun p : E × D => f p.1 p.2)) (hg : Continuous g) :
    Continuous (Function.uncurry (fun d e => g (f e d))) :=
  hg.comp (hf.comp continuous_swap)

lemma section_cont [TopologicalSpace E] [TopologicalSpace D] {f : E → D → E} {g : E → ℝ}
    (hf : Continuous (fun p : E × D => f p.1 p.2)) (hg : Continuous g) (d : D) :
    Continuous fun e => g (f e d) :=
  hg.comp (hf.comp (continuous_id.prodMk (continuous_const (y:=d))))

lemma marginal_continuous {g : GaugeField (N*2) → ℝ} (hg : Continuous g) :
    Continuous (marginal g) := by
  have he : Continuous (Function.uncurry (fun X : Retained N =>
      fun U : GaugeField (N*2) => g (rebuild U X))) :=
    flip_cont (f:=rebuild (N:=N)) (rebuild_continuous N) hg
  simpa only [MeasureTheory.setIntegral_univ] using!
    continuous_parametric_integral_of_continuous (μ:=gaugeMeasure (N*2)) he isCompact_univ

lemma marginal_nonneg {g : GaugeField (N*2) → ℝ} (hg : ∀ U, 0 ≤ g U) (X : Retained N) :
    0 ≤ marginal g X := integral_nonneg fun _ => hg _

lemma marginal_positive {g : GaugeField (N*2) → ℝ} (hc : Continuous g)
    (hg : ∀ U, 0 ≤ g U) (hf : 0 < g (trivialField (N*2))) : 0 < marginal g 1 := by
  have he : Continuous (fun U : GaugeField (N*2) => g (rebuild U 1)) :=
    section_cont (f:=rebuild (N:=N)) (rebuild_continuous N) hc 1
  have h := he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ:=gaugeMeasure (N*2))
  rw [marginal,integral_pos_iff_support_of_nonneg (fun _ => hg _) h]
  refine Measure.measure_pos_of_mem_nhds (x:=trivialField (N*2)) _ ?_
  have hp : 0 < g (rebuild (trivialField (N*2)) (1:Retained N)) := by
    rw [rebuild_trivial]
    exact hf
  exact (he.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ => ne_of_gt

end ChargeLimit.Haar
