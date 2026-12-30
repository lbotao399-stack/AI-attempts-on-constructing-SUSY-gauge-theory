import XuGap.SharpSeaBorel
import XuGap.SharpSeaHistory

/-!
# Change only the arguments to the designated spectral lines

The physical experiment, source signs, incident contacts, measured
births, scalar and law do not change. The initial comparison argument
in S is overwritten and need not itself be regular.
-/

noncomputable section
open MeasureTheory XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.Measured.Sea
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω]
    (S : Experiment n I Ω) (T : Ω → Fine n →ₗ[ℂ] Fine n)

def substitute : Experiment n I Ω := { S with t := fun i ω => pull (T ω) (S.r i ω) }

theorem raw_unchanged (ω : Ω) (l : List I) :
    (substitute S T).raw ω l = S.raw ω l := rfl

theorem rest_unchanged (ω : Ω) : (substitute S T).rest ω = S.rest ω := rfl

theorem draw_unchanged (ω : Ω) : (substitute S T).draw ω = S.draw ω := rfl

theorem tilt_unchanged : (substitute S T).μ = S.μ := rfl

theorem regular_read (ht : Borel T)
    (hr : ∀ i, Measurable (S.r i)) (hf : ∀ i, Measurable (S.f i))
    (hb : ∀ i j, Measurable (S.b i j))
    (hw : ∀ i j (x : S.D.live S.β → ℝ), Measurable x →
      Measurable (fun z => S.w i j z.val (x z))) :
    (substitute S T).Regular :=
  ⟨hr,fun i => ht.pull_row (hr i),hf,hb,hw⟩

theorem regular_substitution (ht : Borel T) (h : S.Regular) :
    (substitute S T).Regular :=
  regular_read S T ht h.shifted h.incident h.birth h.test

#print axioms XuGap.SharpLow.substitute
#print axioms XuGap.SharpLow.raw_unchanged
#print axioms XuGap.SharpLow.rest_unchanged
#print axioms XuGap.SharpLow.draw_unchanged
#print axioms XuGap.SharpLow.tilt_unchanged
#print axioms XuGap.SharpLow.regular_read
#print axioms XuGap.SharpLow.regular_substitution

end XuGap.SharpLow
