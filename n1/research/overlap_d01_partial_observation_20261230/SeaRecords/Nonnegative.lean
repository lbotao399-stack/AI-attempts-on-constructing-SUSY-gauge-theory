import SeaRecords.Event
import SeaRecords.Finite

/-! Nonnegative tests of the projected pair with the original vacuum. A single record event attains the exact optimum for the spin partner. -/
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
include hs in
theorem total (hf : Controlled s f A) (hw : Controlled s w B) :
    (∫ p, direction s f w p ∂variation s f w) =
      s.read 2 (fun U => fields U (f U) (w U)) := by
  have e := represent hs hf hw (q:=fun _ => (1:ℂ)) measurable_const (fun _ => by simp)
  simpa only [value_const hs,one_mul] using e.symm

include hs in
theorem interval_bound (hf : Controlled s f A) (hw : Controlled s w B)
    (hm : m ≤ full s) {q : Spectator s} (hq : Measurable[m] q)
    (hb : ∀ p, ∃ t ∈ Set.Icc (0:ℝ) 1, q p = (t:ℂ)) :
    ‖value s f w q‖ ≤ (best s f w m + ‖s.read 2 (fun U => fields U (f U) (w U))‖) / 2 := by
  haveI := finite hs hf hw
  rw [represent hs hf hw (hq.mono hm le_rfl) (fun x => (real_interval (hb x)).2),
    ← total hs hf hw]
  exact disk_upper hm (direction_int hs hf hw) hq (fun x => (real_interval (hb x)).1)

include hs in
theorem spin_event (hf : Controlled s f A) (hm : m ≤ full s) :
    ∃ q : Spectator s, Measurable[m] q ∧ (∀ p, q p = 0 ∨ q p = 1) ∧
      ‖value s f (spinFamily s f) q‖ =
        (best s f (spinFamily s f) m + ‖orderedPair s f‖) / 2 := by
  have hw := spin_control hf
  haveI := finite hs hf hw
  obtain ⟨q,hq,hb,ee⟩ := max_event hm (direction_int hs hf hw) (real_direction hs f)
  refine ⟨q,hq,hb,?_⟩
  rw [represent hs hf hw (hq.mono hm le_rfl) (event_unit hb),ee,total hs hf hw]
  rfl

def positive_scores (s : ActualU1ResidualStage) (f w : Family s)
    (m : MeasurableSpace (Field s × ℝ)) : Set ℝ :=
  {x | ∃ q : Spectator s, Measurable[m] q ∧
    (∀ p, ∃ t ∈ Set.Icc (0:ℝ) 1, q p = (t:ℂ)) ∧ ‖value s f w q‖ = x}

include hs in
theorem spin_positive_optimum (hf : Controlled s f A) (hm : m ≤ full s) :
    IsGreatest (positive_scores s f (spinFamily s f) m)
      ((best s f (spinFamily s f) m + ‖orderedPair s f‖) / 2) := by
  obtain ⟨q,hq,hb,ee⟩ := spin_event hs hf hm
  refine ⟨⟨q,hq,fun p => event_interval (hb p),ee⟩,?_⟩
  rintro _ ⟨r,hr,ht,rfl⟩
  exact interval_bound hs hf (spin_control hf) hm hr ht

#print axioms XuGap.SeaRecords.total
#print axioms XuGap.SeaRecords.interval_bound
#print axioms XuGap.SeaRecords.spin_event
#print axioms XuGap.SeaRecords.positive_scores
#print axioms XuGap.SeaRecords.spin_positive_optimum

end XuGap.SeaRecords
