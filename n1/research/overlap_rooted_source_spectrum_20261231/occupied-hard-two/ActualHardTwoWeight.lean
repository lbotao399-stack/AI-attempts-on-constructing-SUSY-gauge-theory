import ActualHardTwoIntegral

/-! The exact positive altered gauge-only density of the hard-two
pushdown, and all-source undivided conditional coefficient control.
The full physical Wilson weight couples the held links R; independence
of bare Haar coordinates is never used as independence of marked means. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Matrix Complex MeasureTheory
open scoped Matrix BigOperators

variable (N : ℕ+)

def effectiveWeight (β : ℝ) (c : Paper.SU2→ℝ) (V : Paper.GaugeField N) : ℝ :=
  ∫ R,Paper.wilsonWeight β c (restore N R V) ∂rMeasure N

theorem restore_measurable (V : Paper.GaugeField N) :
    Measurable (fun R : RField N=>restore N R V) :=
  (hardTwoEquiv N).symm.measurable.comp (measurable_id.prodMk measurable_const)

theorem fine_weight_bounded (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c) :
    ∃ B,∀ U : Paper.GaugeField (N*2),‖Paper.wilsonWeight β c U‖≤B := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Paper.wilsonFamily N β hc).continuous.continuousOn
  exact ⟨B,fun U=>hB U (Set.mem_univ _)⟩

theorem fiber_weight_integrable (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) :
    Integrable (fun R : RField N=>Paper.wilsonWeight β c (restore N R V)) (rMeasure N) := by
  obtain ⟨B,hB⟩ := fine_weight_bounded N β hc
  exact Integrable.of_bound ((Paper.wilsonFamily N β hc).continuous.measurable.comp
    (restore_measurable N V)).aestronglyMeasurable B (ae_of_all _ fun R=>hB _)

theorem effectiveWeight_nonnegative (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) :
    0≤effectiveWeight N β c V :=
  integral_nonneg (fun R=>(Paper.wilsonFamily N β hc).nonneg (restore N R V))

theorem effectiveWeight_integrable (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c) :
    Integrable (effectiveWeight N β c) (Paper.gaugeMeasure N) := by
  obtain ⟨B,hB⟩ := fine_weight_bounded N β hc
  have hi : Integrable (fun p : RField N×Paper.GaugeField N=>
      Paper.wilsonWeight β c (restore N p.1 p.2))
        ((rMeasure N).prod (Paper.gaugeMeasure N)) := by
    apply Integrable.of_bound _ B (ae_of_all _ fun p=>hB _)
    exact ((Paper.wilsonFamily N β hc).continuous.measurable.comp
       (hardTwoEquiv N).symm.measurable).aestronglyMeasurable
  exact hi.integral_prod_right

/-- The actual coarse weight is the positive scalar pushdown of the
full Wilson weight, with its normalization preserved exactly. -/
theorem effectiveWeight_total (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c) :
    ∫ V,effectiveWeight N β c V ∂Paper.gaugeMeasure N =
      ∫ U : Paper.GaugeField (N*2),Paper.wilsonWeight β c U ∂Paper.gaugeMeasure (N*2) := by
  obtain ⟨B,hB⟩ := fine_weight_bounded N β hc
  have hi : Integrable (fun p : RField N×Paper.GaugeField N=>
      Paper.wilsonWeight β c (restore N p.1 p.2))
        ((rMeasure N).prod (Paper.gaugeMeasure N)) := by
    apply Integrable.of_bound _ B (ae_of_all _ fun p=>hB _)
    exact ((Paper.wilsonFamily N β hc).continuous.measurable.comp
       (hardTwoEquiv N).symm.measurable).aestronglyMeasurable
  unfold effectiveWeight
  rw [←integral_prod_symm _ hi]
  exact ((hardTwo_preserving N).symm (hardTwoEquiv N)).integral_comp' _

/-- Every actual bounded measurable joint gauge mark has a genuine
integrable R fiber value, including fibers whose scalar weight is zero. -/
theorem fineGaugeCoefficient_fiber_integrable (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (q : Paper.GaugeField (N*2)→ℂ) (hm : Measurable q)
    (B : ℝ) (hb : ∀ U,‖q U‖≤B) (V : Paper.GaugeField N) :
    Integrable (fun R : RField N=>(Paper.wilsonWeight β c (restore N R V):ℂ)*
      q (restore N R V)) (rMeasure N) := by
  obtain ⟨C,hC⟩ := fine_weight_bounded N β hc
  have hC0 : 0≤C := (norm_nonneg _).trans (hC (Paper.trivialField (N*2)))
  refine Integrable.of_bound ?_ (C*B) ?_
  · exact ((Complex.continuous_ofReal.measurable.comp
      (Paper.wilsonFamily N β hc).continuous.measurable).mul hm |>.comp
      (restore_measurable N V)).aestronglyMeasurable
  · exact ae_of_all _ fun R=>by
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul (hC _) (hb _) (norm_nonneg _) hC0

/-- Actual undivided coefficient control in every coarse fiber: the
bound is local to V and proportional to the same real W_eff. No inverse. -/
theorem fineGaugeCoefficient_bound (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (q : Paper.GaugeField (N*2)→ℂ) (hm : Measurable q)
    (B : ℝ) (hb : ∀ U,‖q U‖≤B) (V : Paper.GaugeField N) :
    ‖fineGaugeCoefficient N β c q V‖ ≤ B*effectiveWeight N β c V := by
  have hi := fineGaugeCoefficient_fiber_integrable N β hc q hm B hb V
  unfold fineGaugeCoefficient effectiveWeight
  calc
    ‖∫ R,(Paper.wilsonWeight β c (restore N R V):ℂ)*q (restore N R V) ∂rMeasure N‖
      ≤ ∫ R,‖(Paper.wilsonWeight β c (restore N R V):ℂ)*q (restore N R V)‖ ∂rMeasure N :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ R,B*Paper.wilsonWeight β c (restore N R V) ∂rMeasure N := by
      apply integral_mono hi.norm ((fiber_weight_integrable N β hc V).const_mul B)
      intro R
      dsimp only
      have hnn : 0≤Paper.wilsonWeight β c (restore N R V) :=
        (Paper.wilsonFamily N β hc).nonneg _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnn,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb _) hnn
    _ = _ := integral_const_mul _ _

/-- Every zero coarse fiber has zero undivided joint marked coefficient,
with no 'normalize by zero' convention. This is a true property of the
actual altered scalar measure, not a Pfaffian-zero assertion. -/
theorem zero_effectiveWeight_fiber_zero (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) (hzero : effectiveWeight N β c V=0)
    (q : Paper.GaugeField (N*2)→ℂ) :
    fineGaugeCoefficient N β c q V=0 := by
  have h := (integral_eq_zero_iff_of_nonneg
    (fun R=>(Paper.wilsonFamily N β hc).nonneg (restore N R V))
    (fiber_weight_integrable N β hc V)).mp hzero
  unfold fineGaugeCoefficient
  have he : (fun R=>(Paper.wilsonWeight β c (restore N R V):ℂ)*q (restore N R V))
      =ᵐ[rMeasure N] fun _=>0 := by
    filter_upwards [h] with R hR
    change Paper.wilsonWeight β c (restore N R V)=0 at hR
    simp [hR]
  rw [integral_congr_ae he,integral_zero]

/-- Gauge-independent marked scalar factor one is exactly W_eff;
inserting corrected bilinear-only held spin words introduces no
extra fine gauge-marker connected cumulant at this hard-two step. -/
theorem fineGaugeCoefficient_one (β : ℝ) (c : Paper.SU2→ℝ)
    (V : Paper.GaugeField N) :
    fineGaugeCoefficient N β c (fun _=>1) V=(effectiveWeight N β c V:ℂ) := by
  unfold fineGaugeCoefficient effectiveWeight
  simp only [mul_one]
  exact integral_ofReal

/-- A nonzero effective gauge weight is supported on the actual regular
coarse fermion field. This is the SAME V entering the physical overlap,
not a coarse-law substitute. -/
theorem effectiveWeight_regular (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) (hV : effectiveWeight N β c V≠0) : Paper.Regular V := by
  by_contra hn
  have hz (R : RField N) : Paper.wilsonWeight β c (restore N R V)=0 := by
    by_contra hR
    have h := (Paper.wilsonFamily N β hc).regular (restore N R V) hR
    rw [hardTwo_inverse_coarse N R V] at h
    exact hn h
  apply hV
  simp [effectiveWeight,hz]

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.restore_measurable
#print axioms Step17Source.Occupied.HardTwo.fine_weight_bounded
#print axioms Step17Source.Occupied.HardTwo.fiber_weight_integrable
#print axioms Step17Source.Occupied.HardTwo.effectiveWeight_nonnegative
#print axioms Step17Source.Occupied.HardTwo.effectiveWeight_integrable
#print axioms Step17Source.Occupied.HardTwo.effectiveWeight_total
#print axioms Step17Source.Occupied.HardTwo.fineGaugeCoefficient_fiber_integrable
#print axioms Step17Source.Occupied.HardTwo.fineGaugeCoefficient_bound
#print axioms Step17Source.Occupied.HardTwo.zero_effectiveWeight_fiber_zero
#print axioms Step17Source.Occupied.HardTwo.fineGaugeCoefficient_one
#print axioms Step17Source.Occupied.HardTwo.effectiveWeight_regular
