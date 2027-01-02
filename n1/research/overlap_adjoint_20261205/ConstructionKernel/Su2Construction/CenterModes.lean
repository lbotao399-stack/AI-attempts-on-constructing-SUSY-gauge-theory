import Su2Construction.CenterIndex
import Su2Construction.CenterDomain
import Su2Construction.Saturation

/-! Transport PhysicalModes and ModeSaturation to the corrected
support. Detection in a Haar integral uses no background normalization. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower
open ActualU1AdjointAlgebraU01 ActualU1BlockShiftU01 ActualU1AdjointChordU01
open ActualU1WilsonGapAlgebraU01 ActualU1MatrixSpectralU01 ActualU1PolarityConvergenceU01
open ActualU1PolaritySpectralU01

attribute [local instance] slot_nonzero
variable (r : FixedRegulator) {B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2}
variable (U : r.gaugeConfig)

theorem bg_actual_kernel (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0}) (u : r.slots → ℂ) :
    orderRow u ᵥ* actualForm r U = 0 ↔ r.actualD U *ᵥ u = 0 := by
  rw [actualForm,transpose_kernel _ (bg_skew_majorana r.beta U _ ha),majoranaMatrix,
    ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    apply Matrix.mulVec_injective_of_isUnit (charge_unit r.geometry.even)
    rw [Matrix.mulVec_zero]
    exact h
  · intro h
    change charge *ᵥ (r.actualD U *ᵥ u) = 0
    rw [h,Matrix.mulVec_zero]

theorem bg_actual_count (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0}) :
    nullity (actualForm r U) = modeCount r U := by
  let E : LinearMap.ker (r.actualD U).mulVecLin ≃ₗ[ℂ] radical (actualForm r U) := {
    toFun := fun u => ⟨orderRow u.val,(bg_actual_kernel r U ha _).mpr u.property⟩
    invFun := fun z => ⟨unsort _ z.val,(bg_actual_kernel r U ha _).mp
      (by rw [orderRow_unsort]; exact z.property)⟩
    left_inv := fun u => Subtype.ext (unsort_orderRow _)
    right_inv := fun z => Subtype.ext (orderRow_unsort _)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  exact E.finrank_eq.symm

variable (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0})
include ha

theorem bg_physical_detection {k : ℕ} (f : Fin k → r.slots → ℂ) :
    Detects (actualForm r U) (orderRows f) ↔ seesModes r U f := by
  constructor
  · intro h z hz hm
    apply (order_zero z).mp
    refine h _ ((bg_actual_kernel r U ha _).mpr hz) ?_
    intro j
    exact (ordered_dot _ _).trans (hm j)
  · intro h z hz hm
    have hv : r.actualD U *ᵥ unsort _ z = 0 := by
      rw [← bg_actual_kernel r U ha,orderRow_unsort]
      exact hz
    have t : unsort _ z = 0 := by
      apply h _ hv
      intro j
      rw [← ordered_dot,orderRow_unsort]
      exact hm j
    rw [← orderRow_unsort z,t]
    rfl

theorem bg_physical_leading :
    Below (actualForm r U) (modeCount r U) ∧ Survives (actualForm r U) (modeCount r U) ∧
      Even (modeCount r U) ∧ modeCount r U ≤ slotCount r.geometry.n := by
  rw [← bg_actual_count r U ha]
  exact leading_degree _ (bg_skew_majorana r.beta U masslessTuning ha) (slot_even _)

theorem bg_first_physical_source :
    ∃ f : Fin (modeCount r U) → r.slots → ℂ,
      fieldWord U masslessTuning (modeCount r U) f ≠ 0 := by
  obtain ⟨f,hf⟩ := (bg_physical_leading r U ha).2.1
  let g := fun j => unsort _ (f j)
  refine ⟨g,?_⟩
  change orderedWord _ _ (actualForm r U) (orderRows g) ≠ 0
  rw [show orderRows g = f from funext fun j => orderRow_unsort _]
  exact hf

theorem bg_necessary_modes {k : ℕ} (f : Fin k → r.slots → ℂ)
    (hf : fieldWord U masslessTuning k f ≠ 0) : modeCount r U ≤ k ∧ seesModes r U f := by
  refine ⟨le_of_not_gt (fun h => hf ((bg_physical_leading r U ha).1 k h (orderRows f))),?_⟩
  exact (bg_physical_detection r U ha f).mp
    (kernel_detected _ (bg_skew_majorana r.beta U _ ha) _ hf)

theorem bg_exact_saturation {k : ℕ} (f : Fin k → r.slots → ℂ) (hk : modeCount r U = k) :
    fieldWord U masslessTuning k f ≠ 0 ↔ seesModes r U f :=
  (saturation_iff _ (bg_skew_majorana r.beta U _ ha) (orderRows f) (slot_even _)
    ((bg_actual_count r U ha).trans hk)).trans (bg_physical_detection r U ha f)

theorem bg_saturated_coefficient {k : ℕ} (f g : Fin k → r.slots → ℂ) (hk : modeCount r U = k)
    (hf : seesModes r U f) :
    fieldWord U masslessTuning k g = fieldWord U masslessTuning k f *
      (pairing (actualForm r U) (orderRows f) (orderRows g)).det := by
  obtain ⟨b,_,e,_⟩ := bg_physical_leading r U ha
  rw [hk] at b e
  exact saturated_det _ (bg_skew_majorana r.beta U _ ha) (orderRows f) (orderRows g) b e
    ((bg_exact_saturation r U ha f hk).mpr hf)

omit ha in
theorem bg_detect (hnz : backgroundWeight r.beta B U ≠ 0) :
    ∃ f : Fin (modeCount r U) → r.slots → ℂ, seesModes r U f ∧
      fieldWord U masslessTuning (modeCount r U) f ≠ 0 ∧
      ∃ c : r.gaugeConfig → ℂ, Continuous c ∧
        0 < (backgroundSource r.beta masslessTuning B (fun _ => f) c).re := by
  letI := links_full r.geometry.n
  letI := links_probability r.geometry.n
  have ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0} := subset_closure hnz
  obtain ⟨f,hf⟩ := bg_first_physical_source r U ha
  let w := fun V => (backgroundWeight r.beta B V : ℂ) *
    fieldWord V masslessTuning (modeCount r U) f
  have hc : Continuous w :=
    background_word_continuous B r.beta masslessTuning _ (fun _ => f) continuous_const
  have hn : w U ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hnz) hf
  refine ⟨f,(bg_necessary_modes r U ha f hf).2,hf,fun V => conj (w V),hc.star,?_⟩
  have he : backgroundSource r.beta masslessTuning B (fun _ => f) (fun V => conj (w V)) =
      ((∫ V, ‖w V‖^2 ∂linkMeasure r.geometry.n : ℝ) : ℂ) := by
    simp only [backgroundSource,w,← integral_complex_ofReal,Complex.ofReal_pow,Complex.conj_mul']
  rw [he,Complex.ofReal_re]
  exact (hc.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))

end XuGap.Su2Construction
end
