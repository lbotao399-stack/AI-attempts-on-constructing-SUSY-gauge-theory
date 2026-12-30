import SectorAssembly

open Set MeasureTheory Filter
namespace DotD12Version

section Generic
variable {Y Z : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [TopologicalSpace Z] [T2Space Z]

/-- Almost-everywhere equal versions continuous on the same closed set
agree everywhere on the support of that restricted measure. -/
theorem eqOn_restricted_support (ν : Measure Y) {K : Set Y}
    (hK : IsClosed K) {f g : Y → Z}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (heq : f =ᵐ[ν.restrict K] g) :
    EqOn f g (ν.restrict K).support := by
  let E : Set K := {x | f x = g x}
  have hE : IsClosed E := isClosed_eq
    (continuousOn_iff_continuous_restrict.1 hf)
    (continuousOn_iff_continuous_restrict.1 hg)
  have hclosed : IsClosed ((↑) '' E : Set Y) :=
    hK.isClosedMap_subtype_val E hE
  have hae : ((↑) '' E : Set Y) ∈ ae (ν.restrict K) := by
    filter_upwards [ae_restrict_mem hK.measurableSet, heq] with x hx hfg
    exact ⟨⟨x, hx⟩, hfg, rfl⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Measure.support_subset_of_isClosed hclosed hae hx
  exact hy

end Generic

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]

/-- In the assembled D12 selection, any second version continuous on
the very same compact core and ae-equal there has exactly the selected
word values. No atom hypothesis or global uniqueness is required. -/
theorem selected_word_versions (μ : Measure X) (F : X → Y) (G : Set X)
    (words : ℕ → Y → ℂ) (coords : ℕ → Y → ℝ)
    (s : DotD12Assembly.Selected μ F G words coords)
    (other : ℕ → Y → ℂ)
    (hcont : ∀ j, ContinuousOn (other j) s.K1)
    (hae : ∀ j, words j =ᵐ[(μ.map F).restrict s.K1] other j) :
    ∀ j, words j s.point = other j s.point := by
  intro j
  apply eqOn_restricted_support (μ.map F) s.continuity_compact.isClosed
    (s.word_continuity j) (hcont j) (hae j)
  rw [← s.core_is_support]
  exact s.point_stages 0

end DotD12Version
#print axioms DotD12Version.eqOn_restricted_support
#print axioms DotD12Version.selected_word_versions
