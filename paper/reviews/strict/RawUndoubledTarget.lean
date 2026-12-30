import UndoubledFiniteSource

/-! Actual raw target Berezin functional, not Paper.Theory.original's auxiliary
Gaussian. The proved target Weight compatibility is an explicit input. -/
namespace Paper
open Matrix Complex MeasureTheory Module
noncomputable section
variable {N : ℕ+}

def rawKernel (cut : Lattice N) (U : GaugeField (N*2)) : FieldOp N :=
  onSpin chargeConj * overlap cut (fermionLinks U)

def rawTargetSource (cut : Lattice N) (w : Weight N) :
    SourceFamily (GaugeField (N*2)) (Grassmann N) where
  measure := gaugeMeasure (N*2)
  finite := inferInstance
  source U := (w.density U : ℂ) • (berezinOn ∘ₗ LinearMap.mulLeft ℂ
    (gaussianOn (rawKernel cut U)))
  integrable A := by
    classical
    let M : GaugeField (N*2) → FieldOp N := fun U => of fun p q =>
      {U | Regular (fermionLinks U)}.indicator
        (fun U => rawKernel cut U p q) U
    have hc : ContinuousOn (rawKernel cut) {U | Regular (fermionLinks U)} := by
      unfold rawKernel
      exact continuousOn_const.mul ((overlap_continuous cut).comp links_continuous.continuousOn fun _ h => h)
    have g : Tame fun U => gaussianOn (M U) := tame_gaussian fun p q =>
      mask_measurable (fun U h => ((continuous_id.matrix_elem p q).continuousAt.comp_continuousWithinAt (hc U h)))
    have d : ∃ C, ∀ U, ‖(w.density U:ℂ)‖ ≤ C := continuous_bounded (continuous_ofReal.comp w.continuous)
    obtain ⟨a,C,hC⟩ := (g.smul (measurable_ofReal.comp w.continuous.measurable) d)
      (berezinOn ∘ₗ LinearMap.mulRight ℂ A)
    refine (Integrable.of_bound a.aestronglyMeasurable C (ae_of_all _ hC)).congr (ae_of_all _ fun U => ?_)
    by_cases h : w.density U = 0
    · simp [h]
    have e : M U = rawKernel cut U := by
      ext p q
      exact Set.indicator_of_mem (s:={U | Regular (fermionLinks U)}) (w.regular U h)
        (fun U => rawKernel cut U p q)
    simp only [Function.comp_apply,e,map_smul,LinearMap.smul_apply]
    rfl

/-- Exact raw target equality before any gauge marginal or contact transform. -/
theorem rawTargetSource_value (β : ℝ) (c : SU2 → ℝ) (w : Weight N)
    (hw : ∀ U, w.density U = wilsonWeight β c U)
    (F : GaugeField (N*2) → Grassmann N) :
    (rawTargetSource (fun _ => ((N.val/2 : ℕ) : ZMod N.val)) w).value F = latticeIntegral β c F := by
  unfold SourceFamily.value latticeIntegral rawTargetSource
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change ((w.density U : ℂ) • (berezinOn ∘ₗ LinearMap.mulLeft ℂ
    (gaussianOn (rawKernel (fun _ => ((N.val/2 : ℕ) : ZMod N.val)) U)))) (F U) = _
  rw [LinearMap.smul_apply,hw]
  rfl

/-- Exact one-link gauge marginal of the literal raw target, all V-only observables.
Original fine U-dependent observables instead require their true joint conditional
functional as additional source coefficients. Nothing is silently discarded. -/
theorem rawTarget_undoubled_reentry (β : ℝ) (c : SU2 → ℝ) (w : Weight N)
    (hw : ∀ U, w.density U = wilsonWeight β c U) :
    ∃ S : UndoubledTheory N, S.measure = (gaugeMeasure (N*2)).map (fermionLinks (N:=N)) ∧
      ∀ O : GaugeField N → Grassmann N, Tame O →
        S.value O = latticeIntegral β c (O ∘ fermionLinks) := by
  let T := rawTargetSource (fun _ => ((N.val/2 : ℕ) : ZMod N.val)) w
  obtain ⟨S,hM,hV⟩ := source_push T links_continuous.measurable
  refine ⟨S,hM,fun O hO => (hV O hO).trans ?_⟩
  exact rawTargetSource_value β c w hw _
/-- Integrability of a genuinely retained bounded measurable finite source. -/
lemma SourceFamily.integrable_tame {X V : Type*} [MeasurableSpace X] [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] (T : SourceFamily X V) {F : X → V} (h : Tame F) :
    Integrable (fun x => T.source x (F x)) T.measure := by
  have e : (fun x => T.source x (F x)) = fun x => ∑ i, (finBasis ℂ V).coord i (F x) • T.source x (finBasis ℂ V i) := by
    funext x; exact Tame.expand F (T.source x) x
  rw [e]
  refine integrable_finsetSum _ fun i _ => ?_
  obtain ⟨a,C,hC⟩ := h ((finBasis ℂ V).coord i)
  exact (T.integrable _).bdd_mul a.aestronglyMeasurable (ae_of_all _ hC)

/-- Exact inherited raw marker F(U), BEFORE the actual gauge pushdown. All its
original gauge and odd reads are retained; ordering is explicitly F(U)*A. -/
def SourceFamily.markLeft {X : Type*} [MeasurableSpace X] (T : SourceFamily X (Grassmann N))
    (F : X → Grassmann N) (hF : Tame F) : SourceFamily X (Grassmann N) where
  measure := T.measure
  finite := T.finite
  source x := T.source x ∘ₗ LinearMap.mulLeft ℂ (F x)
  integrable A := T.integrable_tame (hF.mul (tame_const A))

/-- Genuine conditional source for ANY retained original fine marker. This same
family is then transported by the actual normalized source response at later steps. -/
theorem rawTarget_marked_undoubled_reentry (β : ℝ) (c : SU2 → ℝ) (w : Weight N)
    (hw : ∀ U, w.density U = wilsonWeight β c U)
    (F : GaugeField (N*2) → Grassmann N) (hF : Tame F) :
    ∃ S : UndoubledTheory N, S.measure = (gaugeMeasure (N*2)).map (fermionLinks (N:=N)) ∧
      ∀ O : GaugeField N → Grassmann N, Tame O →
        S.value O = latticeIntegral β c (fun U => F U * O (fermionLinks U)) := by
  let T := rawTargetSource (fun _ => ((N.val/2 : ℕ) : ZMod N.val)) w
  obtain ⟨S,hM,hV⟩ := source_push (T.markLeft F hF) links_continuous.measurable
  refine ⟨S,hM,fun O hO => (hV O hO).trans ?_⟩
  exact rawTargetSource_value β c w hw _

end
end Paper
