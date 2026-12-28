import XuGap.VacuumAxial
import XuGap.AxialSymbolLimit

/-!
# The differentiated axial tests in both chiral orientations
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

theorem PointMultiplet.axialTest_slot (F : PointMultiplet X.fields.susy V τ)
    (i : Fin 2) (z : WeylPair) :
    F.rightHook.j i z = F.axialTest (spinUnit i) z ∧
    F.leftHook.j i z = F.axialTest z (spinUnit i) :=
  F.axial_slots LinearMap.id i z

theorem PointMultiplet.curl_directions (F : PointMultiplet X.fields.susy V τ)
    (z : WeylPair) :
    F.rightHook.axialCurl z =
      F.rightHook.direction (F.axialTest (spinUnit 1) z) (spinUnit 0) z -
      F.rightHook.direction (F.axialTest (spinUnit 0) z) (spinUnit 1) z ∧
    F.leftHook.axialCurl z =
      F.rightHook.direction (F.axialTest z (spinUnit 1)) z (spinUnit 0) -
      F.rightHook.direction (F.axialTest z (spinUnit 0)) z (spinUnit 1) := by
  rw [HookFrame.axialCurl,HookFrame.axialCurl,(F.axialTest_slot 1 z).1,
    (F.axialTest_slot 0 z).1,(F.axialTest_slot 1 z).2,(F.axialTest_slot 0 z).2,
    ← F.swap_direction _ (spinUnit 0) z,← F.swap_direction _ (spinUnit 1) z]
  simp only [HookFrame.direction_unit,and_self]

theorem MultipletLabels.curl_control (z : WeylPair) :
    F.rightHook.axialCurl z ∈ a.controlled a.axialMeasure ∧
    F.leftHook.axialCurl z ∈ a.controlled a.axialMeasure := by
  rw [(F.curl_directions z).1,(F.curl_directions z).2]
  constructor <;> exact Submodule.sub_mem _
    (a.control_derivative (a.test_control _ _) _ _)
    (a.control_derivative (a.test_control _ _) _ _)

theorem MultipletLabels.double_direction (v w : V) (u z x y : WeylPair) :
    ∀ᵐ k ∂a.axialMeasure, Tendsto (fun r => ‖a.zoom a.axialMeasure k r
        (momentumPair k u z • v - momentumPair k x y • w)‖^2) (𝓝[>] 0) (𝓝 0) →
      a.density a.axialMeasure (F.rightHook.direction v u z - F.rightHook.direction w x y) k = 0 := by
  filter_upwards [a.zoom_direction a.axialMeasure u z v,a.zoom_direction a.axialMeasure x y w,
    a.zoom_limit a.axialMeasure (F.rightHook.direction v u z - F.rightHook.direction w x y)]
    with k hv hw h
  intro ht
  have h0 : Tendsto (fun r => a.zoom a.axialMeasure k r
      (momentumPair k u z • v - momentumPair k x y • w)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt
  have g := (hv.sub hw).add (h0.const_smul Complex.I)
  rw [sub_zero,smul_zero,add_zero] at g
  have h1 : Tendsto (fun r => a.zoom a.axialMeasure k r
      (F.rightHook.direction v u z - F.rightHook.direction w x y)) (𝓝[>] 0) (𝓝 0) := by
    refine g.congr' ?_
    filter_upwards with r
    simp only [map_sub,map_smul,mul_smul,smul_sub]
    abel
  apply tendsto_nhds_unique h
  simpa using h1.norm.pow 2

#print axioms XuGap.PointMultiplet.axialTest_slot
#print axioms XuGap.PointMultiplet.curl_directions
#print axioms XuGap.MultipletLabels.curl_control
#print axioms XuGap.MultipletLabels.double_direction

end XuGap
