import D4Bridge.OneProfile
import D4Bridge.RateTensor

/-! Necessity follows from the norm of the one fixed kernel.
Sufficiency uses the small annuli, the conjugate vacuum and locality. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : PointForm S.resolution.pieces)

theorem necessary_profile (d : ℝ)
    (h : Tendsto (fun E : ℝ => ‖originOp A E‖ / E^d) (𝓝[>] 0) (𝓝 0)) :
    SharpAnnuli A d := by
  refine ⟨0,le_rfl,fun t _ _ => ?_⟩
  rw [zero_mul]
  have ht : Tendsto (relativeRing A d t) (𝓝[>] 0) (𝓝 0) := by
    have h' := h.const_mul (shellCost centerRing.test)
    rw [mul_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
    · filter_upwards [small_energy] with E he
      exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg he.1.le _)
    · filter_upwards [small_energy] with E he
      rw [relativeRing,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (shellRead_norm centerRing.test (t*E)
        (A:=fun x => S.transport x (originOp A E))
        (fun x => S.transport_bound x (originOp A E))) (Real.rpow_nonneg he.1.le d)
  exact ht.limsup_eq.le

variable {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) {d : ℝ}

theorem profile_iff (hd : 3/2 ≤ d) (hu : d ≤ 6) (w : WardLocality X.fields)
    (hv : RateVacuum X a d) (h : SmallAnnuli (X.fields.form a) d) :
    SharpAnnuli (X.fields.form a) d ↔
      Tendsto (fun E : ℝ => ‖originOp (X.fields.form a) E‖ / E^d)
        (𝓝[>] 0) (𝓝 0) :=
  ⟨fun b => rate_limit X a d (by linarith) w hv (one_profile _ hd hu h b),
    necessary_profile _ _⟩

theorem profile_tensor {κ : Type*} [Fintype κ] [Nonempty κ] (b : κ → ι)
    (hd : 3/2 ≤ d) (hu : d ≤ 6) (w : WardLocality X.fields)
    (hv : ∀ j, RateVacuum X (b j) d)
    (h : ∀ j, SmallAnnuli (X.fields.form (b j)) d)
    (hs : ∀ j, SharpAnnuli (X.fields.form (b j)) d) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), magnitude (fun j => originOp (X.fields.form (b j))) E ≤ δ * E^d :=
  rate_tensor X d b (by linarith) w hv (fun j => one_profile _ hd hu (h j) (hs j)) δ hδ

#print axioms XuGap.NativeSchwartz.necessary_profile
#print axioms XuGap.NativeSchwartz.profile_iff
#print axioms XuGap.NativeSchwartz.profile_tensor
end XuGap.NativeSchwartz
