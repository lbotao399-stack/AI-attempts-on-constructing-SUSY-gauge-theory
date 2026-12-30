import RealSupport

/-!
# Turning a bounded density into a single Hilbert vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

open Ward XuGap Energy
variable {T : Theory}

def amp (f : ℝ → ℝ≥0∞) (p : FourMomentum) : ℂ := ↑(√(f p.1).toReal)

theorem amp_bound {f : ℝ → ℝ≥0∞} (m : Measurable f) {n : ℕ} (h : ∀ r, f r ≤ n) :
    BoundedSymbol (amp f) := by
  have e : Measurable (amp f) :=
    Complex.measurable_ofReal.comp ((m.comp measurable_fst).ennreal_toReal.sqrt)
  refine ⟨e,√((n : ℝ≥0∞).toReal),fun p => ?_⟩
  rw [amp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (h _))

theorem eval_density (b : Base T) (x : T.H) {f : ℝ → ℝ≥0∞}
    (m : Measurable f) {n : ℕ} (h : ∀ r, f r ≤ n)
    (s : Set ℝ) (a : MeasurableSet s) :
    ‖proj b s (b.J.read (amp f) x)‖^2 = ((marginal b x).withDensity f s).toReal := by
  have k : BoundedSymbol (fun p => window s p * amp f p) := by
    obtain ⟨i,C,u⟩ := amp_bound m h
    refine ⟨(window_bounded a).1.mul i,C,fun p => ?_⟩
    by_cases z : p.1 ∈ s
    · simpa [window,z] using u p
    · simpa [window,z] using (norm_nonneg _).trans (u p)
  have e : (fun p => ‖window s p * amp f p‖^2) =
      fun p : FourMomentum => s.indicator (fun r => (f r).toReal) p.1 := by
    funext p
    by_cases r : p.1 ∈ s
    · simp [window,r,amp,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt]
    · simp [window,r]
  change ‖(b.J.read (window s) * b.J.read (amp f)) x‖^2 = _
  rw [← b.J.mul (window_bounded a) (amp_bound m h),b.J.square k,e,
    withDensity_apply _ a,← integral_toReal m.aemeasurable
      (Eventually.of_forall fun r => (h r).trans_lt (ENNReal.natCast_lt_top n)),
    ← integral_indicator a]
  exact (integral_map measurable_fst.aemeasurable
    (m.ennreal_toReal.indicator a).aestronglyMeasurable).symm

theorem bounded_law (b : Base T) (x : T.H) {f : ℝ → ℝ≥0∞}
    (m : Measurable f) {n : ℕ} (h : ∀ r, f r ≤ n)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (e : (marginal b x).withDensity f = ν) :
    marginal b (b.J.read (amp f) x) = ν := by
  ext1 s ms
  haveI := finite b (b.J.read (amp f) x)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← window_norm b s ms,eval_density b x m h s ms,e]

#print axioms GoT.Realization.amp
#print axioms GoT.Realization.amp_bound
#print axioms GoT.Realization.eval_density
#print axioms GoT.Realization.bounded_law
end GoT.Realization
