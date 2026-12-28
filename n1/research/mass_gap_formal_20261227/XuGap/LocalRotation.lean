import XuGap.RotationMix
import XuGap.ParityMix
import XuGap.OddSlice

/-!
# Rotating a local reading without increasing its radius
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable (a : L) (R : Momentum ≃ₗᵢ[ℝ] Momentum)
    (hr : ∀ x, R x = X.action.position a x)

theorem ContinuumSector.rotation_grade :
    (X.action.symmetry a).V.conj X.fields.grade.core = X.fields.grade.core := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (X.action.symmetry a).V.surjective y
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  exact Subtype.ext (X.gradedMotion a x).symm

theorem ContinuumSector.project_rotation (i : ι) (f : SpaceTest) :
    X.fields.grade.project (X.fields.parity i)
      ((X.action.symmetry a).V.conj (X.fields.smear i f).act) =
      (X.action.symmetry a).V.conj (X.fields.smear i f).act := by
  have h := congrArg (X.action.symmetry a).V.conj
    (CoreField.grade_twice _ (X.fields.odd_even i f))
  rw [CoreSymmetry.multiply,CoreSymmetry.multiply,X.rotation_grade,
    apply_ite (⇑(X.action.symmetry a).V.conj),map_neg] at h
  rw [X.fields.grade.decompose h,if_pos rfl]

include hr in
theorem ContinuumSector.carries_rotation (r : ℝ) :
    Carries (X.action.symmetry a) X.fields (Metric.closedBall 0 r) (Metric.closedBall 0 r) := by
  intro i f hf hs
  obtain ⟨u,hu,ht,he⟩ := rotated_test R f hf
  rw [← X.project_rotation a,X.mixed_rotation a R hr i f u hf hu he]
  apply LocalPolynomial.project_sum _ _ _ hu
  intro y hy
  obtain ⟨z,hz,rfl⟩ := ht hy
  simpa using hs hz

include hr in
theorem ContinuumSector.local_rotation {e : GapScale} {r : ℝ} {p : Bool} {u v : H}
    (h : LocalVector X.fields (columnBall e r 0) p X.fields.vacuum u v) :
    LocalVector X.fields (columnBall e r 0) p X.fields.vacuum
      ((X.action.motion a).W u) ((X.action.motion a).W v) := by
  have he : (X.action.symmetry a).V X.fields.vacuum = X.fields.vacuum :=
    Subtype.ext (X.fixed a)
  simp only [columnBall,map_zero,smul_zero] at h ⊢
  have ha := (X.carries_rotation a R hr _).vector h
  rw [he] at ha
  exact ha

#print axioms XuGap.ContinuumSector.rotation_grade
#print axioms XuGap.ContinuumSector.project_rotation
#print axioms XuGap.ContinuumSector.carries_rotation
#print axioms XuGap.ContinuumSector.local_rotation

end XuGap
