import XuGap.TwistedWords

/-!
# A dense family of twisted smooth preparations

Obtain the density for every energy seminorm from cyclicity in
energy norms, including the empty word at degree zero.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : UnitResolution H} {F : ContinuumFields R ι} {i : ι}
    {A B U V : CoreField R.smooth}

def distantStates (F : ContinuumFields R ι) (i : ι) : Submodule ℂ R.smooth where
  carrier := {v | ∃ A B, DistantWord F i A B ∧ A.act F.vacuum = v}
  zero_mem' := by
    let O : CoreField R.smooth := ⟨0,0,fun u v => by simp⟩
    exact ⟨O,O,⟨∅,isCompact_empty,fun _ _ _ => by simp [O]⟩,rfl⟩
  add_mem' := by
    rintro _ _ ⟨A,B,h,rfl⟩ ⟨U,V,k,rfl⟩
    exact ⟨_,_,h.plus k,rfl⟩
  smul_mem' := by
    rintro c _ ⟨A,B,h,rfl⟩
    exact ⟨_,_,h.smul c,rfl⟩

theorem ContinuumFields.distant (F : ContinuumFields R ι) (i : ι) :
    F.generated ≤ distantStates F i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  induction l with
  | nil =>
    let U : CoreField R.smooth := ⟨1,1,fun _ _ => rfl⟩
    exact ⟨U,U,⟨∅,isCompact_empty,fun _ _ _ => by simp [U]⟩,rfl⟩
  | cons A l ih =>
    obtain ⟨B,hb⟩ := distant_generator i A.2
    obtain ⟨U,V,h,he⟩ := ih
    exact ⟨_,_,hb.product h,congrArg A.val.act he⟩

def twistedKet (A B : CoreField R.smooth) : LocalKet R.smooth :=
  ⟨A.act,B.act,B.back⟩

def twistedPool (F : ContinuumFields R ι) (i : ι) : Set (LocalKet R.smooth) :=
  {W | ∃ A B, DistantWord F i A B ∧ W = twistedKet A B}

theorem twisted_dense (h : F.cyclic) (i : ι) (m : ℕ) (v : R.smooth) :
    ∃ a : ℕ → LocalKet R.smooth, (∀ j, a j ∈ twistedPool F i) ∧
      Tendsto (fun j => R.pieces.p m ((a j).word F.vacuum - v)) atTop (𝓝 0) := by
  obtain ⟨u,hu⟩ := h v m
  have hw (j : ℕ) : ∃ W ∈ twistedPool F i, W.word F.vacuum = (u j).val := by
    obtain ⟨A,B,g,e⟩ := F.distant i (u j).property
    exact ⟨_,⟨A,B,g,rfl⟩,e⟩
  choose a ha he using hw
  exact ⟨a,ha,by simp_rw [he]; exact hu⟩

#print axioms XuGap.ContinuumFields.distant
#print axioms XuGap.twisted_dense

end XuGap
