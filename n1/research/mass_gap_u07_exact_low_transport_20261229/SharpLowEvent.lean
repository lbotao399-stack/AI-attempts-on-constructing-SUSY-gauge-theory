import XuGap.SharpLowSharp
import XuGap.SharpLowLink
import XuGap.SharpLowNative

/-!
# One Borel success event, common to every vector and row

The sharp cut is closed at the upper endpoint. No countability
assumption on the family of subsequent tests is needed here.
-/

noncomputable section
open LinearMap XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (e : ι → ℝ) (q : ℝ) {c : ℝ} (P : E →ₗ[ℂ] E)

theorem angle_op (hc : 0 ≤ c) :
    Angle b e q c P ↔ ‖(correction P (project b e q)).toContinuousLinearMap‖ ≤ c := by
  constructor
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro x
    apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
    rw [mul_pow]
    exact h.projected x
  · intro h x hx
    let W := (correction P (project b e q)).toContinuousLinearMap
    have h1 : ‖W x‖ ≤ c * ‖x‖ :=
      (W.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    change ‖hidden P (project b e q x)‖ ≤ c * ‖x‖ at h1
    rw [(project_fix x).mpr hx] at h1
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    {u : Ω → Config n} {M : Ω → Fine n →ₗ[ℂ] Y}

def bottom (U : Config n) := project (basis U) (energy U) q

theorem bottom_borel (hu : Measurable u) : Borel (fun ω => bottom q (u ω)) :=
  Borel.sharp (fun ω => basis (u ω)) (fun ω => energy (u ω)) (fun ω => kinetic_symm (u ω))
    (fun ω => native_eigen (u ω)) q ((link_borel hu).adj.comp (link_borel hu))

theorem visible_event (hu : Measurable u) (hm : Borel M) (hc : 0 ≤ c) :
    MeasurableSet {ω | Visible (u ω) (M ω) q c} := by
  haveI := operator_proper (Fine n) (Fine n)
  have hw : Borel (fun ω => correction (retainedSpace (M ω)) (bottom q (u ω))) :=
    hm.initial.rest.comp (bottom_borel q hu)
  simp only [Visible,angle_op _ _ _ _ hc]
  unfold Borel at hw
  exact measurableSet_le hw.norm measurable_const

theorem miss_event (hu : Measurable u) (hm : Borel M) (hc : 0 ≤ c) :
    MeasurableSet {ω | ¬ Visible (u ω) (M ω) q c} :=
  (visible_event q hu hm hc).compl

#print axioms XuGap.SharpLow.angle_op
#print axioms XuGap.SharpLow.bottom
#print axioms XuGap.SharpLow.bottom_borel
#print axioms XuGap.SharpLow.visible_event
#print axioms XuGap.SharpLow.miss_event

end XuGap.SharpLow
