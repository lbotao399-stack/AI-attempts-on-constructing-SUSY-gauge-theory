import ActualPortSU2HaarLight432
import ActualPortAdjointLightIntertwiner432
/-! Exact same target matrix group aliases for the #2155 Haar chart,
without importing unrelated original Step02 physical gauge payload.
Both Haar and Pauli aliases were already proved definitionally equal
to original Paper.haar, Paper.pauli on same matrix group. -/
namespace B1PaperLite
open Matrix MeasureTheory
noncomputable section
abbrev SU2:=Paper.TargetMatrixSU2
abbrev pauli:=Paper.actualPortTargetPauli432
abbrev haar:=Paper.actualPortTargetHaarLight432
scoped instance : ContinuousInv SU2 := ⟨by
  have : Continuous fun g : SU2 => star g.val := continuous_subtype_val.star
  exact this.subtype_mk _⟩
scoped instance : IsTopologicalGroup SU2 where
scoped instance : CompactSpace SU2 := by
  refine isCompact_univ_iff.mp ?_
  have h:=isCompact_univ.image Paper.actualPortSU2MatrixContinuousLight432
  simpa [Set.image_univ, Paper.actualPortSU2MatrixEquiv432.surjective.range_eq] using h
scoped instance : SecondCountableTopology SU2 :=
  inferInstanceAs (SecondCountableTopology {A : Fin 2 → Fin 2 → ℂ // A ∈ (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ))})
scoped instance : MeasurableSpace SU2 := borel _
scoped instance : BorelSpace SU2 := ⟨rfl⟩
scoped instance : haar.IsHaarMeasure := by unfold haar Paper.actualPortTargetHaarLight432;infer_instance
scoped instance : IsProbabilityMeasure haar := ⟨by
  simpa [haar,Paper.actualPortTargetHaarLight432] using Measure.haarMeasure_self (K₀:=(⊤:TopologicalSpace.PositiveCompacts SU2))⟩
theorem unitary_su(g:SU2):g.val∈unitaryGroup (Fin 2) ℂ:=(Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
end
end B1PaperLite
#print axioms B1PaperLite.unitary_su
