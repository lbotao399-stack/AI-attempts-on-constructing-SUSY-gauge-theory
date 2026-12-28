import XuGap.Transport
import XuGap.OperatorLocality

/-!
# Translating a compact field smear on the common core

Translation of the support and translation in Hilbert space
give the same operator on the core. The statement next passes
to the generating graphs, including their full closed domains.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap InnerProductSpace ContDiff ENat
namespace XuGap

def translated (x : Momentum) (O : Set Momentum) : Set Momentum := {y | y-x ∈ O}

theorem translated_compact (x : Momentum) {O : Set Momentum} (h : IsCompact O) :
    IsCompact (translated x O) := by
  have he : translated x O = (fun y => y+x) '' O := by
    ext y
    exact ⟨fun hy => ⟨y-x,hy,sub_add_cancel _ _⟩,by
      rintro ⟨z,hz,rfl⟩
      change z+x-x ∈ O
      rwa [add_sub_cancel_right]⟩
  rw [he]
  exact h.image (continuous_id.add continuous_const)

theorem translated_support (x : Momentum) (f : SpaceTest) :
    tsupport (fun y => f (y-x)) ⊆ translated x (tsupport f) :=
  closure_minimal (fun _ hy => subset_tsupport f hy)
    ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))

theorem translated_test (x : Momentum) (f : SpaceTest) (hf : HasCompactSupport ⇑f) :
    ∃ u : SpaceTest, HasCompactSupport ⇑u ∧ tsupport u ⊆ translated x (tsupport f) ∧
      ∀ y, u (y+x) = f y := by
  have hc : HasCompactSupport (fun y => f (y-x)) :=
    (translated_compact x hf).of_isClosed_subset (isClosed_tsupport _) (translated_support x f)
  have hd : ContDiff ℝ ∞ (fun y => f (y-x)) :=
    f.smooth'.comp (contDiff_id.sub contDiff_const)
  exact ⟨compactSchwartz hd hc,hc,translated_support x f,fun y => by
    change f (y+x-x) = f y
    rw [add_sub_cancel_right]⟩

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

omit [CompleteSpace H] in
theorem JointSpectrum.inverse_move (S : JointSpectrum H) (x : Momentum) (u : H) :
    S.move (-x) (S.move x u) = u := by
  rw [← ContinuousLinearMap.mul_apply,← S.move_add,neg_add_cancel,S.move_zero,
    ContinuousLinearMap.one_apply]

omit [CompleteSpace H] in
theorem JointSpectrum.move_pair (S : JointSpectrum H) (x : Momentum) (u v : H) :
    ⟪S.move x u,S.move x v⟫_ℂ = ⟪u,v⟫_ℂ := by rw [S.move_inner,S.inverse_move]

omit [CompleteSpace H] in
theorem JointSpectrum.translate_back (S : JointSpectrum H) (x : Momentum)
    (v : S.resolution.smooth) : S.translate (-x) (S.translate x v) = v :=
  Subtype.ext (S.inverse_move x _)

theorem ContinuumSector.smear_shift (x : Momentum) (i : ι) (f u : SpaceTest)
    (hf : HasCompactSupport ⇑f) (hu : HasCompactSupport ⇑u) (he : ∀ y, u (y+x) = f y)
    (v : S.resolution.smooth) :
    (X.fields.smear i u).act (S.translate x v) =
      S.translate x ((X.fields.smear i f).act v) := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply S.resolution.dense.eq_zero_of_inner_right (𝕜 := ℂ)
  intro w
  rw [inner_sub_right,sub_eq_zero]
  let a := S.translate (-x) w
  have hw : S.translate x a = w := by
    simpa [a] using S.translate_back (-x) w
  rw [← hw]
  change _ = ⟪S.move x a,S.move x ((X.fields.smear i f).act v)⟫_ℂ
  rw [S.move_pair,X.fields.sample i u hu,X.fields.sample i f hf,
    ← integral_add_right_eq_self (fun y => u y *
      (X.fields.form i).read y (S.translate x a) (S.translate x v)) x]
  apply integral_congr_ae
  filter_upwards with y
  rw [he,X.translate]

#print axioms XuGap.translated_compact
#print axioms XuGap.translated_support
#print axioms XuGap.translated_test
#print axioms XuGap.JointSpectrum.inverse_move
#print axioms XuGap.JointSpectrum.move_pair
#print axioms XuGap.JointSpectrum.translate_back
#print axioms XuGap.ContinuumSector.smear_shift

end XuGap
