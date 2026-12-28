import XuGap.RestAxes

/-!
# The rest axes are a Euclidean isometry on transfer variables
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {g : Λ} {u v : WeylPair} {x k : Momentum} {E : ℝ}
variable (r : RestAxes B u)

theorem RestAxes.isometry (k : Momentum) :
    ‖Z.action.onMomenta r.rot k‖ = ‖k‖ := by
  have h := Z.action.mass r.rot (splitPosition k)
  have yt : splitPosition (Z.action.onMomenta r.rot k) =
      Z.action.momentum r.rot (splitPosition k) := split_joint _
  rw [← yt] at h
  change (Z.action.onMomenta r.rot k 0)^2 - _ = (k 0)^2 - _ at h
  rw [r.time] at h
  have e : ‖Z.action.onMomenta r.rot k‖^2 = ‖k‖^2 := by
    rw [split_square,split_square,r.time]
    linarith
  nlinarith [norm_nonneg (Z.action.onMomenta r.rot k),norm_nonneg k]

def RestAxes.isom : Momentum ≃ₗᵢ[ℝ] Momentum where
  toLinearEquiv := B.linearMomenta r.rot
  norm_map' := r.isometry

theorem RestAxes.isom_time (k : Momentum) : r.isom k 0 = k 0 := r.time k

theorem RestAxes.longitudinal (k : Momentum) :
    r.isom k 0 + r.isom k 3 = ⟪k,spinRay u⟫_ℝ := by
  have e := B.pair r.rot k (spinAxes u 0)
  rw [r.align,spinUnit_zero] at e
  exact e

theorem RestAxes.transverse (hx : x 0 = 0) (hw : ⟪x,spinRay u⟫_ℝ = 0) :
    r.isom x 0 = 0 ∧ r.isom x 3 = 0 := by
  have t := (r.isom_time x).trans hx
  exact ⟨t,by simpa only [t,zero_add] using (r.longitudinal x).trans hw⟩

#print axioms XuGap.RestAxes.isometry
#print axioms XuGap.RestAxes.isom_time
#print axioms XuGap.RestAxes.longitudinal
#print axioms XuGap.RestAxes.transverse

end XuGap
