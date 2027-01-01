import SectorGap.GradeColumn

/-!
# Countably many true words

In a second-countable Hilbert space choose a dense sequence in the
image of the word map itself. Each selected vector is the value of one
compact word. A dense sequence of arbitrary Hilbert vectors would give
insufficient control of the primary vacuum test.
-/

noncomputable section
open XuGap Set
open scoped InnerProductSpace
namespace SectorGap.Register

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : UnitResolution H} {ι : Type}

theorem spans {D : Type} [Nonempty D] [SecondCountableTopology H]
    (f : D → H) (hd : Dense (↑(Submodule.span ℂ (range f)) : Set H)) :
    ∃ w : ℕ → D, Dense (↑(Submodule.span ℂ (range (fun i => f (w i)))) : Set H) := by
  letI : Nonempty (range f) := ⟨⟨f (Classical.arbitrary D),mem_range_self _⟩⟩
  obtain ⟨y,hy⟩ := TopologicalSpace.exists_dense_seq (range f)
  choose w hw using fun i => (y i).property
  let V := Submodule.span ℂ (range (fun i => f (w i)))
  have inc : Submodule.span ℂ (range f) ≤ V.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    change f u ∈ closure (V : Set H)
    have hy' := Metric.mem_closure_iff.mp (hy (⟨f u,mem_range_self _⟩ : range f))
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := hy' ε hε
    refine ⟨(y i : H),?_,hi⟩
    exact Submodule.subset_span ⟨i,hw i⟩
  exact ⟨w,Dense.of_closure (hd.mono inc)⟩

theorem word_map (F G : ContinuumFields R ι) (v : F.vacuum = G.vacuum)
    (h : F.fields univ ⊆ G.fields univ) (w : List (F.fields univ)) :
    ∃ t : List (G.fields univ), G.word t = F.word w := by
  induction w with
  | nil => exact ⟨[],v.symm⟩
  | cons a l ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨⟨a.val,h a.property⟩ :: t,congrArg a.val.act ht⟩

theorem cyclic_image (F G : ContinuumFields R ι) (v : F.vacuum = G.vacuum)
    (h : F.fields univ ⊆ G.fields univ) (hc : F.cyclic) :
    Dense (↑(Submodule.span ℂ (range (fun t => (G.word t:H)))) : Set H) := by
  have a := F.cyclic_hilbert hc
  unfold ContinuumFields.generated at a
  rw [Submodule.map_span,← Set.range_comp] at a
  refine a.mono (Submodule.span_mono ?_)
  rintro _ ⟨w,rfl⟩
  obtain ⟨t,ht⟩ := word_map F G v h w
  exact ⟨t,congrArg Subtype.val ht⟩

variable {S : JointSpectrum H} {L W : Type} [Group L] [TopologicalSpace L]
  (Z : ContinuumSector S L (Bool × W))

theorem word_roster [SecondCountableTopology H] :
    ∃ w : ℕ → List ((selected Z).fields univ),
      Dense (↑(Submodule.span ℂ (range (fun n => ((selected Z).word (w n) : H)))) : Set H) := by
  refine spans (fun t => ((selected Z).word t : H)) ?_
  refine cyclic_image Z.fields (selected Z) rfl ?_ Z.cyclic
  rintro A ⟨i,f,hf,ht,rfl⟩
  exact ⟨i,f,hf,ht,(smear Z i f).symm⟩

#print axioms SectorGap.Register.spans
#print axioms SectorGap.Register.word_roster

end SectorGap.Register
