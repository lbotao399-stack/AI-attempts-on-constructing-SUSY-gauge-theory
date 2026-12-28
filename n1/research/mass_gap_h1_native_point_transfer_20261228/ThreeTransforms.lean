import D4Bridge.AxialGeneration

/-! Equivalence of the full current and reference-line laws to fourteen measured relations at three group elements under polynomiality. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    (par : testParity C) (det : slotDetection C) (cover : pointLabels C)
    (poly : diagonalOrbits C B)

include par det cover poly in
theorem three_iff_laws : threeTransforms C B ↔ C.axialCovariance B ∧ lineCharacter C B := by
  refine ⟨?_,fun h => three_of_laws h.1 h.2⟩
  rintro ⟨d,u,w,hd,hu,hw,td,tu,tw⟩
  let A := pointAction par det cover
  have diag : ∀ {l : Λ} {t : ℂ}, t ≠ 0 → B.matrix l = torusSpin t → lineAt F B A l t :=
    fun ht hl => diagonal_line par det cover poly hd td ht hl
  have us := read_line par det cover tu
  constructor
  · intro g x
    have h := image_action par det cover g (F.axialState x)
    rwa [all_axial diag hu us hw (read_axial par det cover tw) g x] at h
  · intro g t e
    have h := image_action par det cover g F.Bstar
    rwa [(full_borel diag hu us e).2] at h

#print axioms XuGap.NativeSchwartz.three_iff_laws
end XuGap.NativeSchwartz
