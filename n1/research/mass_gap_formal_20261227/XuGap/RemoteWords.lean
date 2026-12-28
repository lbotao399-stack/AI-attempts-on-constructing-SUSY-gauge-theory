import XuGap.ShellSmear
import XuGap.WardWords

/-!
# Remote commutation with the entire polynomial orbit of the vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap ContDiff ENat
namespace XuGap

variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  {R : UnitResolution H} (X : ContinuumSector S L ι)

variable (F : ContinuumFields R ι) (i : ι)

/-- Evenness is needed only for the translated field i.
All parities occur in the vacuum orbit. -/
def ContinuumFields.remote (A : Module.End ℂ R.smooth) : Prop :=
  ∀ x : Momentum, ∀ K : Set Momentum, IsCompact K → ∀ᶠ j : ℕ in atTop,
    ∀ f : SpaceTest, HasCompactSupport ⇑f → tsupport f ⊆ translated (spaceRay j+x) K →
      Commute (F.smear i f).act A

theorem ContinuumFields.remote_word (hi : F.parity i = false) (l : List (F.fields univ)) :
    F.remote i (F.operatorWord l) := by
  induction l with
  | nil => exact fun _ _ _ => Eventually.of_forall (fun _ _ _ _ => Commute.one_right _)
  | cons A l ih =>
    obtain ⟨k,g,hg,_,he⟩ := A.property
    intro x K hK
    filter_upwards [apart_translated_test (x := x) hK hg,ih x K hK] with j hj h
    intro f hf hs
    rw [operatorWord,he]
    refine Commute.mul_right ?_ (h f hf hs)
    simpa only [hi,Bool.false_and,Bool.false_eq_true,if_false] using
      F.localPair i k f g hf hg (apart_mono hj hs (Subset.refl _))

def ContinuumFields.remoteKets : Set (LocalKet R.smooth) :=
  {W | W.twisted = W.word ∧ F.remote i W.word ∧ ∀ u v : R.smooth,
    ⟪(W.word u : H),(v : H)⟫_ℂ = ⟪(u : H),(W.adj v : H)⟫_ℂ}

theorem ContinuumFields.remote_generated (hi : F.parity i = false)
    (v : F.generated) : ∃ W ∈ F.remoteKets i, W.word F.vacuum = v.val := by
  obtain ⟨v,hv⟩ := v
  unfold generated at hv
  change ∃ W ∈ F.remoteKets i, W.word F.vacuum = v
  induction hv using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨l,rfl⟩ := hx
    exact ⟨⟨F.operatorWord l,F.operatorWord l,F.adjointWord l⟩,
      ⟨rfl,F.remote_word i hi l,F.word_adjoint l⟩,F.word_apply l⟩
  | zero =>
    exact ⟨⟨0,0,0⟩,⟨rfl,fun _ _ _ => Eventually.of_forall
      (fun _ _ _ _ => Commute.zero_right _),fun _ _ => by simp⟩,rfl⟩
  | add _ _ _ _ a b =>
    obtain ⟨A,⟨_,ha,hA⟩,rfl⟩ := a
    obtain ⟨B,⟨_,hb,hB⟩,rfl⟩ := b
    refine ⟨⟨A.word+B.word,A.word+B.word,A.adj+B.adj⟩,⟨rfl,?_,?_⟩,rfl⟩
    · intro x K hk
      filter_upwards [ha x K hk,hb x K hk] with _ e f
      exact fun u hu hs => (e u hu hs).add_right (f u hu hs)
    intro u v
    simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_left,inner_add_right,hA,hB]
  | smul c _ _ a =>
    obtain ⟨A,⟨_,ha,hA⟩,rfl⟩ := a
    refine ⟨⟨c • A.word,c • A.word,conj c • A.adj⟩,⟨rfl,?_,?_⟩,rfl⟩
    · intro x K hk
      filter_upwards [ha x K hk] with _ h
      intro u hu hs
      change _ * (c • A.word) = (c • A.word) * _
      rw [smul_mul_assoc,mul_smul_comm,(h u hu hs).eq]
    intro u v
    simp only [LinearMap.smul_apply,Submodule.coe_smul,inner_smul_left,inner_smul_right,hA]

#print axioms XuGap.ContinuumFields.remote_word
#print axioms XuGap.ContinuumFields.remote_generated

end XuGap
