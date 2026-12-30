import SelectedSector.FaceSquares

/-! Pass to the uniform limit against arbitrary integrable complex
half-amplitudes. No regularity of the interior test is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open scoped ComplexConjugate
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {Y : Type} [MeasurableSpace Y] {μ : Measure Y}

omit [SecondCountableTopology X] in
theorem face_integrable {h : Y → ℂ} (hi : Integrable h μ)
    {A : Y → X} (ha : Measurable A) (f : C(X, ℝ)) :
    Integrable (fun y => (f (A y) : ℂ) * h y) μ := by
  refine hi.bdd_mul ((Complex.continuous_ofReal.comp f.continuous).measurable.comp ha).aestronglyMeasurable
    ⟨‖f‖,fun y => ?_⟩
  rw [Complex.norm_real]
  exact f.norm_coe_le_norm _

omit [SecondCountableTopology X] in
theorem face_continuous {h : Y → ℂ} (hi : Integrable h μ)
    {A : Y → X} (ha : Measurable A) :
    Continuous fun f : C(X, ℝ) => ∫ y, (f (A y) : ℂ) * h y ∂μ := by
  refine continuous_iff_continuousAt.2 fun f => ?_
  refine continuousAt_of_dominated (bound := fun y => (‖f‖+1) * ‖h y‖)
    (Eventually.of_forall fun g => (face_integrable hi ha g).aestronglyMeasurable) ?_
    (hi.norm.const_mul _) (.of_forall fun y => ?_)
  · filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one ‖f‖))] with g hg
    exact .of_forall fun y => by
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right ((g.norm_coe_le_norm _).trans (le_of_lt hg)) (norm_nonneg _)
  · exact ((Complex.continuous_ofReal.comp (continuous_eval_const _)).mul continuous_const).continuousAt

variable {h : Y → ℂ} {A B : Y → X}

def facePairing (μ : Measure Y) (h : Y → ℂ) (A B : Y → X) (f : C(X × X, ℝ)) : ℂ :=
  ∫ p, (f (A p.1,B p.2) : ℂ) * (conj (h p.1) * h p.2) ∂μ.prod μ

theorem face_interior (hi : Integrable h μ) :
    Integrable (fun p : Y × Y => conj (h p.1) * h p.2) (μ.prod μ) := by
  have h' : Integrable (fun y => conj (h y)) μ :=
    hi.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
      (Eventually.of_forall fun y => (Complex.norm_conj (h y)).le)
  exact h'.mul_prod hi

theorem face_pairing_continuous (hi : Integrable h μ) (ha : Measurable A) (hb : Measurable B) :
    Continuous (facePairing μ h A B) :=
  face_continuous (face_interior hi) ((ha.comp measurable_fst).prodMk (hb.comp measurable_snd))

#print axioms XuGap.SelectedSector.face_integrable
#print axioms XuGap.SelectedSector.face_continuous
#print axioms XuGap.SelectedSector.facePairing
#print axioms XuGap.SelectedSector.face_interior
#print axioms XuGap.SelectedSector.face_pairing_continuous
end XuGap.SelectedSector
