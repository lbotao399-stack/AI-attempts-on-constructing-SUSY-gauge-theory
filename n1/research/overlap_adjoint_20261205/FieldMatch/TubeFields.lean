import TubeSplit

/-! # The holomorphic left and right field factors on a fixed external band -/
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



variable (C : MultipletChart Z₀ F) {z : Tube} {δ : ℝ}

def tubeLeft (C : MultipletChart Z₀ F) (v : V) (d : ℝ) (z : Tube) : Op H :=
  limUnder atTop (fun e => tubeEnd J d z * C.full v e * tubeRead J (tubeHalf z))

def tubeRight (C : MultipletChart Z₀ F) (v : V) (d : ℝ) (z : Tube) : Op H :=
  limUnder atTop (fun e => tubeRead J (tubeHalf z) * C.full v e * tubeEnd J d z)

omit [CompleteSpace H] in
theorem tube_cut_end (J : JointSpectrum H) (z : Tube) (d : ℝ) :
    J.cut d * tubeEnd J d z = tubeEnd J d z :=
  ((J.cut_comm (tube_band_bounded _ _) d).eq.symm).trans (tube_end_cut J z d)

theorem tube_left_factor (v : V) (d : ℝ) (a : 0 < δ)
    (h : tubeInside (tubeHalf z - tubePosition (δ,0))) :
    Tendsto (fun e => tubeEnd J d z * C.full v e * tubeRead J (tubeHalf z)) atTop
      (𝓝 (tubeEnd J d z * (tubeLegLimit C v d δ).1 *
        tubeRead J (tubeHalf z - tubePosition (δ,0)))) := by
  refine ((tendsto_const_nhds.mul (tube_leg_limit C v d a).fst_nhds).mul
    tendsto_const_nhds).congr' (Eventually.of_forall fun e => ?_)
  change tubeEnd J d z * (J.cut d * C.full v e * tubeHeat J δ) *
    tubeRead J (tubeHalf z - tubePosition (δ,0)) = _
  rw [tube_heat_left J a h]
  simp only [← mul_assoc,tube_end_cut]

theorem tube_right_factor (v : V) (d : ℝ) (a : 0 < δ)
    (h : tubeInside (tubeHalf z - tubePosition (δ,0))) :
    Tendsto (fun e => tubeRead J (tubeHalf z) * C.full v e * tubeEnd J d z) atTop
      (𝓝 (tubeRead J (tubeHalf z - tubePosition (δ,0)) *
        (tubeLegLimit C v d δ).2 * tubeEnd J d z)) := by
  refine ((tendsto_const_nhds.mul (tube_leg_limit C v d a).snd_nhds).mul
    tendsto_const_nhds).congr' (Eventually.of_forall fun e => ?_)
  change tubeRead J (tubeHalf z - tubePosition (δ,0)) *
    (tubeHeat J δ * C.full v e * J.cut d) * tubeEnd J d z = _
  rw [tube_heat_right J a h]
  simp only [mul_assoc,tube_cut_end]

theorem tube_left_limit (v : V) (d : ℝ) (hz : tubeInside z) :
    Tendsto (fun e => tubeEnd J d z * C.full v e * tubeRead J (tubeHalf z)) atTop
      (𝓝 (tubeLeft C v d z)) := by
  obtain ⟨δ,a,h⟩ := tube_split (tube_half hz)
  have hl := tube_left_factor C v d a (z := z) h.self_of_nhds
  rwa [tubeLeft,hl.limUnder_eq]

theorem tube_right_limit (v : V) (d : ℝ) (hz : tubeInside z) :
    Tendsto (fun e => tubeRead J (tubeHalf z) * C.full v e * tubeEnd J d z) atTop
      (𝓝 (tubeRight C v d z)) := by
  obtain ⟨δ,a,h⟩ := tube_split (tube_half hz)
  have hl := tube_right_factor C v d a (z := z) h.self_of_nhds
  rwa [tubeRight,hl.limUnder_eq]

omit [CompleteSpace H] in
theorem tube_middle_diff (J : JointSpectrum H) (h : tubeInside (tubeHalf z - tubePosition (δ,0))) :
    DifferentiableAt ℂ (fun w => tubeRead J (tubeHalf w - tubePosition (δ,0))) z :=
  (tube_read_diff J h).comp z (f := fun w => tubeHalf w - tubePosition (δ,0))
    ((differentiableAt_id.const_smul (1/2 : ℂ)).sub_const _)

theorem tube_left_diff (v : V) (d : ℝ) (hz : tubeInside z) :
    DifferentiableAt ℂ (tubeLeft C v d) z := by
  obtain ⟨δ,a,h⟩ := tube_split (tube_half hz)
  have hw : ∀ᶠ w in 𝓝 z, tubeInside (tubeHalf w - tubePosition (δ,0)) :=
    (continuousAt_id.const_smul (1/2 : ℂ)).eventually h
  apply (((tube_end_diff J d z).mul_const (tubeLegLimit C v d δ).1).mul
    (tube_middle_diff J hw.self_of_nhds)).congr_of_eventuallyEq
  filter_upwards [hw] with w hw'
  exact (tube_left_factor C v d a hw').limUnder_eq

theorem tube_right_diff (v : V) (d : ℝ) (hz : tubeInside z) :
    DifferentiableAt ℂ (tubeRight C v d) z := by
  obtain ⟨δ,a,h⟩ := tube_split (tube_half hz)
  have hw : ∀ᶠ w in 𝓝 z, tubeInside (tubeHalf w - tubePosition (δ,0)) :=
    (continuousAt_id.const_smul (1/2 : ℂ)).eventually h
  apply (((tube_middle_diff J hw.self_of_nhds).mul_const (tubeLegLimit C v d δ).2).mul
    (tube_end_diff J d z)).congr_of_eventuallyEq
  filter_upwards [hw] with w hw'
  exact (tube_right_factor C v d a hw').limUnder_eq

#print axioms XuGap.EnergyUnits.tube_cut_end
#print axioms XuGap.EnergyUnits.tube_left_factor
#print axioms XuGap.EnergyUnits.tube_right_factor
#print axioms XuGap.EnergyUnits.tube_left_limit
#print axioms XuGap.EnergyUnits.tube_right_limit
#print axioms XuGap.EnergyUnits.tube_middle_diff
#print axioms XuGap.EnergyUnits.tube_left_diff
#print axioms XuGap.EnergyUnits.tube_right_diff

end EnergyUnits
end XuGap
