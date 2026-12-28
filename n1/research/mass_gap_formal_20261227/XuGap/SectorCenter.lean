import XuGap.DistantRay
import XuGap.DistantPreps
import XuGap.CenteredReading

/-!
# Zero transfer of a centered physical point form

Every compact test is applied to the given field at its own
spacetime scale. The same smooth preparations work before and
after translating that test.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable (i : ι)
    (h : (X.fields.form i).read 0 X.fields.vacuum X.fields.vacuum = 0)

theorem ContinuumSector.translated_vacuum (x : Momentum) :
    S.translate x X.fields.vacuum = X.fields.vacuum :=
  Subtype.ext (X.move_vac x)

include h in
theorem ContinuumSector.centered_value (x : Momentum) :
    (X.fields.form i).read x X.fields.vacuum X.fields.vacuum = 0 := by
  simpa only [zero_add,X.translated_vacuum] using
    (X.translate i 0 x X.fields.vacuum X.fields.vacuum).trans h

def ContinuumSector.centered_form : CenteredLocal X.translations (X.fields.form i) where
  embed := S.resolution.smooth.subtype
  vac := X.fields.vacuum
  omega := rfl
  words := twistedPool X.fields i
  dense v := twisted_dense X.cyclic i _ v
  adjoint := by
    rintro _ ⟨A,B,_,rfl⟩
    exact DistantWord.adjoint B
  compact g τ ht := by
    obtain ⟨f,hf,hx⟩ := g.local_test ht
    choose t hc hs he using fun x => translated_test x f hf
    let B (x : Momentum) := (X.fields.smear i (t x)).act
    have hb (x : Momentum) (u v : S.resolution.smooth) :
        ⟪(u : H),(B x v : H)⟫_ℂ = spaceSmear g.f
          (fun y => (X.fields.form i).read y u v) τ x := by
      rw [X.fields.sample i (t x) (hc x),← integral_add_right_eq_self
        (fun y => t x y * (X.fields.form i).read y u v) x,← hx]
      apply integral_congr_ae
      filter_upwards with y
      rw [he,add_comm y x]
    refine ⟨B,hb,?_,?_,?_⟩
    · change ⟪(X.fields.vacuum : H),(B 0 X.fields.vacuum : H)⟫_ℂ = 0
      rw [hb]
      simp [spaceSmear,X.centered_value i h]
    · intro x
      have k : t 0 = f := by
        ext y
        simpa using he 0 y
      have q := X.smear_shift x i f (t x) hf (hc x) (he x) X.fields.vacuum
      rw [X.translated_vacuum,← k] at q
      exact congrArg Subtype.val q
    rintro _ ⟨A,U,a,rfl⟩ x
    exact a.ray x hf hc hs

#print axioms XuGap.ContinuumSector.translated_vacuum
#print axioms XuGap.ContinuumSector.centered_value

end XuGap
