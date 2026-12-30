import Paper.Step02

/-! # The invariant measure on lattice gauge fields -/
namespace Paper
open Matrix MeasureTheory

instance : ContinuousInv SU2 := ⟨by
  have : Continuous fun g : SU2 => star g.val := continuous_subtype_val.star
  exact this.subtype_mk _⟩
instance : IsTopologicalGroup SU2 where
instance : CompactSpace SU2 := by
  refine isCompact_iff_compactSpace.mp ?_
  have k : IsCompact {A : Matrix (Fin 2) (Fin 2) ℂ | ∀ i j, A i j ∈ Metric.closedBall (0:ℂ) 1} := by
    have := isCompact_univ_pi (X:=fun _ : Fin 2 => Fin 2 → ℂ) (s:=fun _ => Set.univ.pi fun _ => Metric.closedBall (0:ℂ) 1)
      fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    refine Eq.mp (congrArg IsCompact ?_) this
    ext A
    exact ⟨fun h i j => h i trivial j trivial,fun h i _ j _ => h i j⟩
  refine k.of_isClosed_subset ?_ ?_
  · have e : (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ))={A | A*star A=1} ∩ {A | A.det=1} := by
      ext A; simp [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff]
    rw [e]
    exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
      (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const)
  · intro A hA i j
    rw [mem_closedBall_zero_iff]
    exact entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.mp hA).1 i j
instance : SecondCountableTopology SU2 :=
  inferInstanceAs (SecondCountableTopology {A : Fin 2 → Fin 2 → ℂ // A ∈ (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ))})
noncomputable instance : MeasurableSpace SU2 := borel _
instance : BorelSpace SU2 := ⟨rfl⟩

/-- The normalized invariant measure on `SU(2)`. -/
noncomputable def haar : Measure SU2 := Measure.haarMeasure ⊤
instance : haar.IsHaarMeasure := by unfold haar; infer_instance
instance : IsProbabilityMeasure haar := ⟨by
  have := Measure.haarMeasure_self (K₀:=(⊤ : TopologicalSpace.PositiveCompacts SU2))
  simpa [haar] using this⟩
/-- The product of the invariant measures on the links. -/
noncomputable def gaugeMeasure (N : ℕ+) : Measure (GaugeField N) := Measure.pi fun _ => haar
instance (N : ℕ+) : NeZero N.val := ⟨N.pos.ne'⟩
instance (N : ℕ+) : IsProbabilityMeasure (gaugeMeasure N) := by unfold gaugeMeasure; infer_instance
instance (N : ℕ+) : (gaugeMeasure N).IsOpenPosMeasure := by unfold gaugeMeasure; infer_instance
end Paper
