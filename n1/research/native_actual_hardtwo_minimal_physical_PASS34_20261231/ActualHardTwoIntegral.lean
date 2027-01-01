import ActualHardTwoHaar
import Paper.Theory
import Paper.Partition

/-! Genuine actual hard-two source: an undivided conditional fine
integral over held R at fixed physical V. Same physical Wilson weight,
same fermion kernel, and one signed total vacuum. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Matrix Complex MeasureTheory
open scoped Matrix BigOperators ComplexOrder

variable (N : ℕ+)

abbrev restore (R : RField N) (V : Paper.GaugeField N) : Paper.GaugeField (N*2) :=
  (hardTwoEquiv N).symm (R,V)

def coarseKernel (V : Paper.GaugeField N) : Paper.FieldOp N :=
  Paper.onSpin Paper.chargeConj * Paper.overlap (Paper.opposite N) V

def fiberIntegrand (β : ℝ) (c : Paper.SU2→ℝ)
    (F : Paper.GaugeField (N*2)→Paper.Grassmann N)
    (R : RField N) (V : Paper.GaugeField N) : ℂ :=
  (Paper.wilsonWeight β c (restore N R V):ℂ) *
    Paper.berezin (Paper.gaussian (coarseKernel N V)*F (restore N R V))

def fiberIntegral (β : ℝ) (c : Paper.SU2→ℝ)
    (F : Paper.GaugeField (N*2)→Paper.Grassmann N)
    (V : Paper.GaugeField N) : ℂ :=
  ∫ R, fiberIntegrand N β c F R V ∂rMeasure N

def hardTwoIntegral (β : ℝ) (c : Paper.SU2→ℝ)
    (F : Paper.GaugeField (N*2)→Paper.Grassmann N) : ℂ :=
  ∫ V, fiberIntegral N β c F V ∂Paper.gaugeMeasure N

/-- Pull the known actual target functional integrability through the
measurable Haar isomorphism. Cutoff support and singular fermion fibers
remain in precisely the original integrand. -/
theorem actual_fiber_integrable (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (F : Paper.GaugeField (N*2)→Paper.Grassmann N) (hF : Paper.Tame F) :
    Integrable (fun p : RField N×Paper.GaugeField N => fiberIntegrand N β c F p.1 p.2)
      ((rMeasure N).prod (Paper.gaugeMeasure N)) := by
  have h := (Paper.lattice (Paper.opposite N) (Paper.wilsonFamily N β hc)).integrable_tame hF
  let g : Paper.GaugeField (N*2)→ℂ := fun U => (Paper.wilsonWeight β c U:ℂ)*
    Paper.berezin (Paper.gaussian (coarseKernel N (Paper.fermionLinks U))*F U)
  change Integrable g (Paper.gaugeMeasure (N*2)) at h
  have hh := (((hardTwo_preserving N).symm (hardTwoEquiv N)).integrable_comp_emb
    (hardTwoEquiv N).symm.measurableEmbedding).mpr h
  convert hh using 1
  funext p
  change fiberIntegrand N β c F p.1 p.2 = g ((hardTwoEquiv N).symm p)
  unfold g fiberIntegrand restore
  rw [hardTwo_inverse_coarse N p.1 p.2]

/-- The altered conditional integral in #2018 is the actual literal
latticeIntegral on the author's own fine gauge law, for all tame
Grassmann observables, with coarse V held during the inner R integral. -/
theorem actual_hardTwo_integral (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (F : Paper.GaugeField (N*2)→Paper.Grassmann N) (hF : Paper.Tame F) :
    Paper.latticeIntegral β c F = hardTwoIntegral N β c F := by
  let g : Paper.GaugeField (N*2)→ℂ := fun U => (Paper.wilsonWeight β c U:ℂ)*
    Paper.berezin (Paper.gaussian (coarseKernel N (Paper.fermionLinks U))*F U)
  have hI := ((hardTwo_preserving N).symm (hardTwoEquiv N)).integral_comp' g
  change _ = (∫ U,g U ∂Paper.gaugeMeasure (N*2)) at hI
  change (∫ U,g U ∂Paper.gaugeMeasure (N*2)) = _
  rw [←hI]
  have hh : (fun p : RField N×Paper.GaugeField N=>g ((hardTwoEquiv N).symm p)) =
      fun p=>fiberIntegrand N β c F p.1 p.2 := by
    funext p
    unfold g fiberIntegrand restore
    rw [hardTwo_inverse_coarse N p.1 p.2]
  rw [hh,integral_prod_symm _ (actual_fiber_integrable N β hc F hF)]
  rfl

theorem actual_fiberIntegral_integrable (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (F : Paper.GaugeField (N*2)→Paper.Grassmann N) (hF : Paper.Tame F) :
    Integrable (fiberIntegral N β c F) (Paper.gaugeMeasure N) :=
  (actual_fiber_integrable N β hc F hF).integral_prod_right

theorem hardTwo_vacuum_ne (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c) :
    hardTwoIntegral N β c (fun _=>1)≠0 := by
  rw [←actual_hardTwo_integral N β hc _ (Paper.tame_const 1)]
  -- Actual owner Step03 guarantees the signed partition is nonzero.
  rw [Paper.partition_function β hc]
  have hp := (Paper.finite_functional (Paper.opposite N) (Paper.wilsonFamily N β hc)).2.2.2.1
  exact mul_ne_zero (ne_of_gt hp) Paper.mass_ne

/-- One common signed denominator; never a division at each coarse V. -/
theorem actual_hardTwo_expectation (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (F : Paper.GaugeField (N*2)→Paper.Grassmann N) (hF : Paper.Tame F) :
    Paper.expectation β c F =
      hardTwoIntegral N β c F / hardTwoIntegral N β c (fun _=>1) := by
  unfold Paper.expectation
  rw [actual_hardTwo_integral N β hc F hF,actual_hardTwo_integral N β hc _ (Paper.tame_const 1)]

/-- A fixed scalar gauge source q at the fine links supplies the actual
undivided marked coefficient at each physical V. It carries ALL of the
joint q before integration; no conditional expectation factorization. -/
def fineGaugeCoefficient (β : ℝ) (c : Paper.SU2→ℝ)
    (q : Paper.GaugeField (N*2)→ℂ) (V : Paper.GaugeField N) : ℂ :=
  ∫ R,(Paper.wilsonWeight β c (restore N R V):ℂ)*q (restore N R V) ∂rMeasure N

theorem actual_fiberGauge_coefficient (β : ℝ) (c : Paper.SU2→ℝ)
    (q : Paper.GaugeField (N*2)→ℂ) (A : Paper.Grassmann N)
    (V : Paper.GaugeField N) :
    fiberIntegral N β c (fun U=>q U • A) V =
      fineGaugeCoefficient N β c q V * Paper.berezin (Paper.gaussian (coarseKernel N V)*A) := by
  unfold fiberIntegral fineGaugeCoefficient fiberIntegrand
  rw [←integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun R=>by dsimp only; rw [mul_smul_comm,map_smul,smul_eq_mul]; ring

/-- This is the actual marked coefficient reader before the subsequent
connected decomposition. q can be the joint product of any fixed
fine plaquette read stencils; A is the held original spin exterior. -/
theorem actual_markedCoefficient_integral (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (q : Paper.GaugeField (N*2)→ℂ) (A : Paper.Grassmann N)
    (hm : Measurable q) (hb : ∃ B,∀ U,‖q U‖≤B) :
    Paper.latticeIntegral β c (fun U=>q U • A) =
      ∫ V, fineGaugeCoefficient N β c q V * Paper.berezin (Paper.gaussian (coarseKernel N V)*A)
        ∂Paper.gaugeMeasure N := by
  rw [actual_hardTwo_integral N β hc _ (Paper.Tame.smul hm hb (Paper.tame_const A))]
  unfold hardTwoIntegral
  apply integral_congr_ae
  exact ae_of_all _ fun V=> actual_fiberGauge_coefficient N β c q A V

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.actual_fiber_integrable
#print axioms Step17Source.Occupied.HardTwo.actual_hardTwo_integral
#print axioms Step17Source.Occupied.HardTwo.actual_fiberIntegral_integrable
#print axioms Step17Source.Occupied.HardTwo.hardTwo_vacuum_ne
#print axioms Step17Source.Occupied.HardTwo.actual_hardTwo_expectation
#print axioms Step17Source.Occupied.HardTwo.actual_fiberGauge_coefficient
#print axioms Step17Source.Occupied.HardTwo.actual_markedCoefficient_integral
