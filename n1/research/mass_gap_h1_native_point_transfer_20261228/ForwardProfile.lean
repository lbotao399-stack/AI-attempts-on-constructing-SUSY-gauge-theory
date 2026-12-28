import D4Bridge.DualProfile

/-! By applying the criterion to the conjugate label, decay on the
forward vacuum vector suffices even for a complex field. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι) (a : ι)

theorem dual_sharp {d : ℝ} (h : SharpAnnuli (Z.fields.form a) d) :
    SharpAnnuli (Z.fields.form (Z.fields.conjugate a)) d := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun t ht hu => ?_⟩
  apply le_trans _ (h t ht hu)
  apply le_of_eq
  apply limsup_congr
  filter_upwards [small_energy] with E he
  exact congrArg (fun z : ℝ => z / E^d) (dual_ring_norm Z a he.1.le _)

theorem forward_profile_iff {d : ℝ} (hd : 3/2 ≤ d) (hu : d ≤ 6)
    (w : WardLocality Z.fields)
    (hv : Tendsto (fun E : ℝ => ‖originOp (Z.fields.form a) E Z.fields.vacuum‖ / E^d)
      (𝓝[>] 0) (𝓝 0)) (h : SmallAnnuli (Z.fields.form a) d) :
    SharpAnnuli (Z.fields.form a) d ↔
      Tendsto (fun E : ℝ => ‖originOp (Z.fields.form a) E‖ / E^d)
        (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun b => ?_,necessary_profile _ _⟩
  have p : RateVacuum Z (Z.fields.conjugate a) d := by
    rw [RateVacuum,Z.fields.involutive a]
    exact hv
  have r := (profile_iff Z _ hd hu w p (dual_small Z a h)).mp (dual_sharp Z a b)
  simpa only [originOp,physical_conjugate,ContinuousLinearMap.adjoint.norm_map] using r

#print axioms XuGap.NativeSchwartz.dual_sharp
#print axioms XuGap.NativeSchwartz.forward_profile_iff
end XuGap.NativeSchwartz
