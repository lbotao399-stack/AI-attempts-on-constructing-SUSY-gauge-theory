import SeaMoment.Moment

/-! A joint test reads one link and its height, with an arbitrary Borel selection of heights. -/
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

def onWindow (E : Set ℝ) (φ : Test) : Prop :=
  Measurable φ ∧ (∀ z, ‖φ z‖ ≤ 1) ∧ ∀ z, z.2 ∉ E → φ z = 0

theorem gate_mass (E : Set ℝ) :
    (edgeLaw r a b).real (Set.univ ×ˢ E) = (endpoint r).real E / 2 := by
  haveI := endpoint_finite r
  haveI := coloured_finite a b
  rw [Measure.real,edgeLaw,Measure.prod_prod,coloured_mass,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num),Measure.real]
  ring

theorem gate_bound {E : Set ℝ} (he : MeasurableSet E)
    {φ : Test} (hφ : onWindow E φ) :
    ‖raw (bare r) p i l a b (φ ∘ jointReport (s:=bare r) (.edge p i))‖ ≤
      (endpoint r).real E / 2 := by
  haveI := edge_finite r a b
  let F : Set (SU2 × ℝ) := Set.univ ×ˢ E
  let f := fun z => φ z * polarity a b z
  have hf : MeasurableSet F := MeasurableSet.univ.prod he
  have g : F.indicator f = f := by
    funext z
    by_cases hc : z.2 ∈ E
    · exact Set.indicator_of_mem (show z ∈ F from ⟨Set.mem_univ _,hc⟩) _
    simp [F,f,hc,hφ.2.2 z hc]
  rw [edge_norm r p i l a b hφ.1 hφ.2.1,← gate_mass r a b E]
  change ‖∫ z, f z ∂edgeLaw r a b‖ ≤ (edgeLaw r a b).real F
  conv_lhs => rw [← g,integral_indicator hf]
  have e (z) : ‖f z‖ ≤ 1 := by
    unfold f
    rw [norm_mul,polarity_unit,mul_one]
    exact hφ.2.1 z
  simpa [Measure.real] using
    norm_integral_le_of_norm_le_const (μ:=(edgeLaw r a b).restrict F) (f:=f)
      (Eventually.of_forall e)

#print axioms XuGap.SeaMoment.onWindow
#print axioms XuGap.SeaMoment.gate_mass
#print axioms XuGap.SeaMoment.gate_bound

end XuGap.SeaMoment
