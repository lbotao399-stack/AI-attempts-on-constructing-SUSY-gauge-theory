import XuGap.ActualD01PhysicalWindowSplit
namespace XuGap.ActualD01HistoryWindow
noncomputable section
open scoped Matrix BigOperators
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01PhysicalWindowSplit ActualD01SpectralProjection
open XuGap.OriginalMeasure
variable (r:ActualU1FiniteRegulator)
variable {Ω:Type*} [MeasurableSpace Ω]
/-- Interface only: the selected normalized history must supply this literal Haar marginal.
The measure here is before gauge/Pfaffian weighting; it cannot be a refitted vacuum law. -/
structure HaarHistory where
  law:Measure Ω
  links:Ω → r.gaugeConfig
  measurable_links:Measurable links
  haar_marginal:Measure.map links law=linkMeasure r.geometry.n
variable (h:HaarHistory r (Ω:=Ω))
/-- Actual undivided ordered source in a joint record, with original denominator. -/
def historyDensity (k:ℕ) (rows:Ω → Fin k → r.slots → ℂ) (ω:Ω):ℂ :=
  (gaugeDensity r.beta (h.links ω):ℂ)*
    fieldWord (h.links ω) masslessTuning k (rows ω)/actualU1VacuumDenominator r
def historyWord (k:ℕ) (rows:Ω → Fin k → r.slots → ℂ):ℂ :=
  ∫ ω,historyDensity r h k rows ω ∂h.law
def finiteDensity (q:ActualU1FiniteSourceRequest r) (U:r.gaugeConfig):ℂ :=
  (gaugeDensity r.beta U:ℂ)*fieldWord U masslessTuning q.degree (q.rows U)/
    actualU1VacuumDenominator r
theorem finite_density_original (q:ActualU1FiniteSourceRequest r):
    actualU1SourceFunctional r q= ∫ U,finiteDensity r q U ∂linkMeasure r.geometry.n := by
  unfold actualU1SourceFunctional actualU1SourceNumerator FixedRegulator.originalNumerator numerator finiteDensity
  rw [integral_div]
/-- Forgetting the auxiliary record for a fixed original microscopic source preserves its exact normalization. -/
theorem original_pullback (q:ActualU1FiniteSourceRequest r)
    (hm:AEStronglyMeasurable (finiteDensity r q) (linkMeasure r.geometry.n)):
    historyWord r h q.degree (fun ω=>q.rows (h.links ω))=actualU1SourceFunctional r q := by
  rw [finite_density_original]
  have he:AEStronglyMeasurable (finiteDensity r q) (Measure.map h.links h.law):=by rw [h.haar_marginal]; exact hm
  rw [←h.haar_marginal,integral_map h.measurable_links.aemeasurable he]
  rfl
def lowRows (q:ℝ) (f g:Ω → r.slots → ℂ) (ω:Ω):Fin 2 → r.slots → ℂ :=
  ![f ω ᵥ* lowProjection (h.links ω) q,g ω]
def highRows (q:ℝ) (f g:Ω → r.slots → ℂ) (ω:Ω):Fin 2 → r.slots → ℂ :=
  ![f ω ᵥ* highProjection (h.links ω) q,g ω]
theorem history_opposite_density_split (q:ℝ) (f g:Ω → r.slots → ℂ)
    (hf:∀ ω,f ω ᵥ* chir=f ω) (hg:∀ ω,g ω ᵥ* chir= -g ω) (ω:Ω):
    historyDensity r h 2 (fun ω=>![f ω,g ω]) ω=
      historyDensity r h 2 (lowRows r h q f g) ω+
      historyDensity r h 2 (highRows r h q f g) ω := by
  by_cases ha:gaugeDensity r.beta (h.links ω)=0
  · simp [historyDensity,ha]
  · unfold historyDensity lowRows highRows
    rw [original_opposite_window_split r _ ha q _ _ (hf ω) (hg ω),mul_add,add_div]
theorem history_opposite_word_split (q:ℝ) (f g:Ω → r.slots → ℂ)
    (hf:∀ ω,f ω ᵥ* chir=f ω) (hg:∀ ω,g ω ᵥ* chir= -g ω)
    (hl:Integrable (historyDensity r h 2 (lowRows r h q f g)) h.law)
    (hh:Integrable (historyDensity r h 2 (highRows r h q f g)) h.law):
    historyWord r h 2 (fun ω=>![f ω,g ω])=
      historyWord r h 2 (lowRows r h q f g)+historyWord r h 2 (highRows r h q f g) := by
  unfold historyWord
  calc
    _=∫ ω,(historyDensity r h 2 (lowRows r h q f g) ω+
      historyDensity r h 2 (highRows r h q f g) ω) ∂h.law:=integral_congr_ae (Filter.Eventually.of_forall (history_opposite_density_split r h q f g hf hg))
    _=_:=integral_add hl hh
#print axioms finite_density_original
#print axioms original_pullback
#print axioms history_opposite_density_split
#print axioms history_opposite_word_split
end
end XuGap.ActualD01HistoryWindow
