import SeaMoment.Window

/-! The edge variation on a height window is attained by the signed one-bit test. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaEndpoint
variable (r : FixedRegulator) (p : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)

def bestGate (a b : Fin 3) (E : Set ℝ) (z : SU2 × ℝ) : ℂ :=
  (if channel a b z.1 < 0 then -1 else 1) * SeaFilter.select E z.2

theorem bestGate_valid {E : Set ℝ} (he : MeasurableSet E) :
    onWindow E (bestGate a b E) := by
  refine ⟨?_,?_,?_⟩
  · exact (Measurable.ite (measurableSet_lt ((channel_cont a b).measurable.comp
      measurable_fst) measurable_const) measurable_const measurable_const).mul
        ((select_meas he).comp measurable_snd)
  · intro z
    unfold bestGate
    split <;> simpa using select_bdd E z.2
  · intro z hz
    simp [bestGate,SeaFilter.select,hz]

def windowNorms (E : Set ℝ) : Set ℝ :=
  {t | ∃ φ, onWindow E φ ∧
    ‖raw (bare r) p i l a b (φ ∘ jointReport (s:=bare r) (.edge p i))‖ = t}

theorem actual_maximum {E : Set ℝ} (he : MeasurableSet E) :
    IsGreatest (windowNorms r p i l a b E) ((endpoint r).real E / 2) := by
  constructor
  · exact ⟨bestGate a b E,bestGate_valid a b he,signed_window r p i l a b he⟩
  rintro _ ⟨φ,hφ,rfl⟩
  exact gate_bound r p i l a b he hφ

#print axioms XuGap.SeaMoment.bestGate
#print axioms XuGap.SeaMoment.bestGate_valid
#print axioms XuGap.SeaMoment.windowNorms
#print axioms XuGap.SeaMoment.actual_maximum

end XuGap.SeaMoment
