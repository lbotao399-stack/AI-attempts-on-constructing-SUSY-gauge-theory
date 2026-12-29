import XuGap.ActualCommonRNU18Registry

/-! Choose genuine compact words in the selected fields. A countable
catalogue is a consequence of Hilbert density and separability. -/
noncomputable section
open Set TopologicalSpace
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2100000

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : UnitResolution H} (F : ContinuumFields R ι)

theorem counted_words [SeparableSpace H]
    (h : Dense (↑(F.generated.map R.smooth.subtype) : Set H)) :
    ∃ w : ℕ → List (F.fields univ),
      Dense (↑(Submodule.span ℂ (range (fun n => (F.word (w n) : H)))) : Set H) := by
  let v := fun a : List (F.fields univ) => (F.word a : H)
  let e := denseSeq (range v)
  choose w hw using fun n => (e n).property
  refine ⟨w,?_⟩
  let M := Submodule.span ℂ (range (v ∘ w))
  have hv : range v ⊆ M.topologicalClosure := by
    intro u hu
    refine (denseRange_denseSeq (range v)).induction_on (p := fun z : range v => z.val ∈ M.topologicalClosure)
      (⟨u,hu⟩ : range v) (M.isClosed_topologicalClosure.preimage continuous_subtype_val) ?_
    intro n
    exact M.le_topologicalClosure (Submodule.subset_span ⟨n,hw n⟩)
  apply Dense.of_closure
  apply h.mono
  rintro _ ⟨u,hu,rfl⟩
  change (u : H) ∈ M.topologicalClosure
  change u ∈ Submodule.span ℂ (range F.word) at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l,rfl⟩ := hu
    exact hv ⟨l,rfl⟩
  | zero => exact M.topologicalClosure.zero_mem
  | add _ _ _ _ ha hb => exact M.topologicalClosure.add_mem ha hb
  | smul c _ _ ha => exact M.topologicalClosure.smul_mem c ha

#print axioms XuGap.NativeSchwartz.counted_words
end XuGap.NativeSchwartz
