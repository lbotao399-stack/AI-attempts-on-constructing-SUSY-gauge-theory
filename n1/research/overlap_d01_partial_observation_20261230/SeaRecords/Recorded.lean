import SeaRecords.Cost

/-! The attainable value when only a specified record of the actual field and height can be inspected. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {m l : MeasurableSpace (Field s × ℝ)}

def full (s : ActualU1ResidualStage) : MeasurableSpace (Field s × ℝ) := inferInstance

def magnitudes (s : ActualU1ResidualStage) (f w : Family s)
    (m : MeasurableSpace (Field s × ℝ)) : Set ℝ :=
  {x | ∃ q : Spectator s, Measurable[m] q ∧ (∀ p, ‖q p‖ ≤ 1) ∧ ‖value s f w q‖ = x}

def best (s : ActualU1ResidualStage) (f w : Family s)
    (m : MeasurableSpace (Field s × ℝ)) :=
  visible (variation s f w) m (direction s f w)

def scatter (s : ActualU1ResidualStage) (f w : Family s)
    (m : MeasurableSpace (Field s × ℝ)) :=
  error (variation s f w) (direction s f w) (mean (variation s f w) m (direction s f w))

theorem best_nonneg (s : ActualU1ResidualStage) (f w : Family s)
    (m : MeasurableSpace (Field s × ℝ)) : 0 ≤ best s f w m := visible_nonneg _ _ _

include hs in
theorem direction_int (hf : Controlled s f A) (hw : Controlled s w B) :
    Integrable (direction s f w) (variation s f w) := by
  haveI := finite hs hf hw
  exact (integrable_const (1:ℝ)).mono' (direction_meas hs hf.meas hw.meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => (direction_norm s f w p).le)

include hs in
theorem restricted_optimum (hf : Controlled s f A) (hw : Controlled s w B)
    (hm : m ≤ full s) :
    IsGreatest (magnitudes s f w m) (best s f w m) := by
  haveI := finite hs hf hw
  have hi := direction_int hs hf hw
  constructor
  · have hq := phase_meas (variation s f w) m (direction s f w)
    have hb := fun p => (phase_unit (variation s f w) m (direction s f w) p).le
    refine ⟨_,hq,hb,?_⟩
    rw [represent hs hf hw (hq.mono hm le_rfl) hb, attain hm hi,Complex.norm_real]
    exact Real.norm_of_nonneg (best_nonneg s f w m)
  · rintro _ ⟨q,hq,hb,rfl⟩
    rw [represent hs hf hw (hq.mono hm le_rfl) hb]
    exact upper hm hi hq hb

include hs in
theorem best_mono (hf : Controlled s f A) (hw : Controlled s w B)
    (hl : l ≤ full s) (hm : m ≤ l) : best s f w m ≤ best s f w l := by
  haveI := finite hs hf hw
  exact improves_on_refinement hl hm (direction_int hs hf hw)

include hs in
theorem best_le (hf : Controlled s f A) (hw : Controlled s w B)
    (hm : m ≤ full s) : best s f w m ≤ readTV s f w := by
  obtain ⟨q,_,hb,e⟩ := (restricted_optimum hs hf hw hm).1
  rw [← e]
  simpa using value_bound hs hf hw (q:=q) (M:=1) (fun U _ c _ => hb (U,c))

#print axioms XuGap.SeaRecords.full
#print axioms XuGap.SeaRecords.magnitudes
#print axioms XuGap.SeaRecords.best
#print axioms XuGap.SeaRecords.scatter
#print axioms XuGap.SeaRecords.best_nonneg
#print axioms XuGap.SeaRecords.direction_int
#print axioms XuGap.SeaRecords.restricted_optimum
#print axioms XuGap.SeaRecords.best_mono
#print axioms XuGap.SeaRecords.best_le

end XuGap.SeaRecords
