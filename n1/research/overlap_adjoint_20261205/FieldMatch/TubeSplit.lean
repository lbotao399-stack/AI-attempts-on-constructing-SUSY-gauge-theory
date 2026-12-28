import TubeLegs

/-! # Removal of a fixed heat factor on an open tube neighborhood -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



variable {z w : Tube} {δ : ℝ}

theorem tube_add (hz : tubeInside z) (hw : tubeInside w) : tubeInside (z+w) := by
  obtain ⟨a,ha,h⟩ := hz
  obtain ⟨b,hb,g⟩ := hw
  refine ⟨a+b,add_pos ha hb,?_⟩
  intro p hp
  rw [ContinuousLinearMap.add_apply,Complex.add_re]
  linarith [h p hp,g p hp]

def tubeHalf (z : Tube) := (1/2 : ℂ) • z

theorem tube_half (hz : tubeInside z) : tubeInside (tubeHalf z) := by
  obtain ⟨a,ha,h⟩ := hz
  refine ⟨a/2,half_pos ha,?_⟩
  intro p hp
  have g : (1/2:ℂ) = ((1/2:ℝ) : ℂ) := by push_cast; rfl
  rw [tubeHalf,g,ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith [h p hp]

theorem tube_split (hz : tubeInside z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ w in 𝓝 z, tubeInside (w - tubePosition (δ,0)) := by
  obtain ⟨a,ha,h⟩ := hz
  refine ⟨a/2,half_pos ha,?_⟩
  have hw : tubeInside (z - tubePosition (a/2,0)) := by
    refine ⟨a/2,half_pos ha,?_⟩
    intro p hp
    rw [ContinuousLinearMap.sub_apply,Complex.sub_re,tube_real,← tube_norm hp]
    linarith [h p hp]
  exact (continuous_id.sub continuous_const).continuousAt.eventually (tube_open.mem_nhds hw)

omit [CompleteSpace H] in
theorem tube_heat_left (J : JointSpectrum H) (a : 0 < δ)
    (h : tubeInside (z - tubePosition (δ,0))) :
    tubeRead J z = tubeHeat J δ * tubeRead J (z - tubePosition (δ,0)) := by
  have g : 0 < ((δ,0) : FourMomentum).1 := a
  rw [tubeHeat,← tube_euclidean J g,tube_read_mul J (tube_position g) h,add_sub_cancel]

omit [CompleteSpace H] in
theorem tube_heat_right (J : JointSpectrum H) (a : 0 < δ)
    (h : tubeInside (z - tubePosition (δ,0))) :
    tubeRead J z = tubeRead J (z - tubePosition (δ,0)) * tubeHeat J δ := by
  have g : 0 < ((δ,0) : FourMomentum).1 := a
  rw [tubeHeat,← tube_euclidean J g,tube_read_mul J h (tube_position g),sub_add_cancel]

omit [CompleteSpace H] in
theorem tube_read_diff (J : JointSpectrum H) (a : tubeInside z) :
    DifferentiableAt ℂ (tubeRead J) z := by
  obtain ⟨r,hr,h⟩ := a
  exact tube_differentiable J tubeCone_meas h hr

omit [CompleteSpace H] in
theorem tube_end_diff (J : JointSpectrum H) (d : ℝ) (z : Tube) :
    DifferentiableAt ℂ (tubeEnd J d) z :=
  (tube_differentiable J (tubeBand_meas d) (tube_band_damped ((-1/2:ℂ) • z) d)
    zero_lt_one).comp z (differentiableAt_id.const_smul _)

#print axioms XuGap.EnergyUnits.tube_add
#print axioms XuGap.EnergyUnits.tube_half
#print axioms XuGap.EnergyUnits.tube_split
#print axioms XuGap.EnergyUnits.tube_heat_left
#print axioms XuGap.EnergyUnits.tube_heat_right
#print axioms XuGap.EnergyUnits.tube_read_diff
#print axioms XuGap.EnergyUnits.tube_end_diff

end EnergyUnits
end XuGap
