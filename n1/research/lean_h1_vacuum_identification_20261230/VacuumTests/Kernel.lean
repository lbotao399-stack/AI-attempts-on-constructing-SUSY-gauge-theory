import VacuumTests.Readings

/-! A single zero vacuum vector detects the point relation on all original smooth pairs. The argument separates compact smears before recovering the point. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι}

open NativeSchwartz
variable (Z : ContinuumSector J Λ ι)

theorem sampled_limit (a b : J.resolution.smooth) (c : ι →₀ ℂ) :
    Tendsto (fun n => ⟪a,smear Z (localSample 0 n) c b⟫_ℂ) atTop
      (𝓝 (labelValue Z a b c)) := by
  have h (v : J.resolution.smooth) : J.translate (-(0 : Momentum)) v = v := by
    rw [neg_zero]
    apply Subtype.ext
    change J.move 0 v = _
    rw [J.move_zero]
    rfl
  have ht := localSample_limit 0 (source_cont Z a b c)
  rw [h,h] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  exact (source_eval Z a b (localSample_compact 0 n) c).symm

theorem zero_smear {c : ι →₀ ℂ} (hc : state Z c = 0) {f : SpaceTest}
    (hf : HasCompactSupport ⇑f) : smear Z f c = 0 := by
  apply polynomial_zero (smear_local Z hf c)
  apply ext_inner_left ℂ
  intro a
  simp only [source_eval Z a Z.fields.vacuum hf c,Z.translated_vacuum,
    (vacuum_iff Z c).mp hc,mul_zero,integral_zero,inner_zero_right]

theorem state_kernel (c : ι →₀ ℂ) :
    state Z c = 0 ↔ ∀ a b, labelValue Z a b c = 0 := by
  constructor
  · intro h a b
    apply tendsto_nhds_unique (sampled_limit Z a b c)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      simp only [zero_smear Z h (localSample_compact 0 n),LinearMap.zero_apply,inner_zero_right])
  exact fun h => (vacuum_iff Z c).mpr (fun a => h a _)

theorem same_state (c d : ι →₀ ℂ) :
    state Z c = state Z d ↔ ∀ a b, labelValue Z a b c = labelValue Z a b d := by
  simpa only [map_sub,sub_eq_zero] using state_kernel Z (c-d)

#print axioms XuGap.VacuumTests.sampled_limit
#print axioms XuGap.VacuumTests.zero_smear
#print axioms XuGap.VacuumTests.state_kernel
#print axioms XuGap.VacuumTests.same_state

end XuGap.VacuumTests
