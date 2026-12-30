import SeaRecords.Constant
import SeaRecords.Table
import SeaRecords.Bins

/-! Each cell uses one original reading. Sum its norm only after taking the gauge integral with the common divisor. -/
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
variable {Y : Type*} {R : Field s × ℝ → Y}

def select (R : Field s × ℝ → Y) (i : Y) : Spectator s :=
  Set.indicator {p | R p = i} (fun _ => (1:ℂ))

include hs in
theorem read_cell (hf : Controlled s f A) (hw : Controlled s w B)
    (hr : information R ≤ full s) (i : Y) :
    value s f w (select R i) = cell (variation s f w) (direction s f w) R i := by
  have h : MeasurableSet {p | R p = i} := hr _ (cell_meas R i)
  have hq : Measurable (select R i) := measurable_const.indicator h
  have hb : ∀ p, ‖select R i p‖ ≤ 1 := fun p => by
    unfold select
    by_cases e : p ∈ {p | R p = i} <;> simp only [Set.indicator,e] <;> simp
  rw [represent hs hf hw hq hb,cell,← integral_indicator h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  by_cases e : R p = i <;> simp [select,Set.indicator,e]

include hs in
theorem sum_after_integral [Fintype Y] (hf : Controlled s f A) (hw : Controlled s w B)
    (hr : information R ≤ full s) :
    best s f w (information R) = ∑ i, ‖value s f w (select R i)‖ := by
  haveI := finite hs hf hw
  simp_rw [read_cell hs hf hw hr]
  exact finite_optimum hr (direction_int hs hf hw)

include hs in
theorem blank_record (hf : Controlled s f A) (hw : Controlled s w B) :
    best s f w ⊥ = ‖s.read 2 (fun U => fields U (f U) (w U))‖ := by
  let r : Field s × ℝ → Unit := fun _ => ()
  have e : information r = ⊥ := MeasurableSpace.comap_const _
  rw [← e,sum_after_integral hs hf hw (e.le.trans bot_le)]
  have h : select r () = (fun _ => 1) := by funext p; simp [select,r]
  simp [h,value_const hs]

#print axioms XuGap.SeaRecords.select
#print axioms XuGap.SeaRecords.read_cell
#print axioms XuGap.SeaRecords.sum_after_integral
#print axioms XuGap.SeaRecords.blank_record

end XuGap.SeaRecords
