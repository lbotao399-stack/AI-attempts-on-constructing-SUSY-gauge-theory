import D4Bridge.TestCoverage

/-! Parity projection is applied to a linear combination before the
charge acts. No parity agreement on the label set is necessary. -/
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

theorem local_slot (C : MultipletChart Z F) {O : Set Momentum} (z : ℂ)
    (p : Bool) (f : SpaceTest) (hf : HasCompactSupport ⇑f) (hs : tsupport f ⊆ O) (v : V) :
    gradedAction (Z.fields.susy.spin z) p (C.readTest p f v) ∈
      Submodule.span ℂ (CoreField.act '' Z.fields.fields O) := by
  let D := Submodule.span ℂ (CoreField.act '' Z.fields.fields O)
  have mem (x : V) : C.readTest (!p) f x ∈ D := by
    exact Submodule.subset_span ⟨_,⟨C.label (!p) x, f,hf,hs,rfl⟩, (C.sample f hf (!p) x).symm⟩
  have h : descentPhase • gradedAction (Z.fields.susy.spin z) p (C.readTest p f v) ∈ D := by
    rw [spin_read]
    exact mem _
  have hn : descentPhase ≠ 0 := Complex.exp_ne_zero _
  simpa only [inv_smul_smul₀ hn] using D.smul_mem (descentPhase⁻¹) h

theorem ward_of_tests (h : coversTests C) (d : testParity C) : WardLocality Z.fields := by
  intro z O i f hf hs
  let p := Z.fields.parity i
  let L := (gradedAction (Z.fields.susy.spin z) p).comp (gradePart Z.fields.grade.core p)
  let D := Submodule.span ℂ (CoreField.act '' Z.fields.fields O)
  have lift : ∀ a ∈ Submodule.span ℂ (samplesIn C (tsupport f)), L a ∈ D := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨q,g,v,hg,hsub,rfl⟩ := ha
      change gradedAction _ _ (gradePart _ _ _) ∈ D
      rw [gradePart_eval _ _ _ _ (d q g hg v)]
      split_ifs with eq
      · rw [eq]
        exact local_slot C z _ g hg (hsub.trans hs) v
      · rw [map_zero]
        exact D.zero_mem
    | zero => rw [map_zero]; exact D.zero_mem
    | add _ _ _ _ a b => rw [map_add]; exact D.add_mem a b
    | smul c _ _ a => rw [map_smul]; exact D.smul_mem c a
  have t := lift _ (h i f hf)
  dsimp only [L,LinearMap.comp_apply] at t
  rw [gradePart_eval _ _ _ _ (CoreField.grade_twice _ (Z.fields.odd_even i f)),
    if_pos (show p = Z.fields.parity i from rfl)] at t
  change gradedDiff _ _ p ∈ D
  exact (show ∀ q, gradedAction (Z.fields.susy.spin z) q (Z.fields.smear i f).act ∈ D →
    gradedDiff (Z.fields.susy.spin z) (Z.fields.smear i f).act q ∈ D from
      fun q => by cases q <;> exact id) p t

#print axioms XuGap.NativeSchwartz.local_slot
#print axioms XuGap.NativeSchwartz.ward_of_tests
end XuGap.NativeSchwartz
