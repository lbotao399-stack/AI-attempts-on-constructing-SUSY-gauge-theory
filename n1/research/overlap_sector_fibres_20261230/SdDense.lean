import SdClaim

/-!
# A countable sequence of continuous functions dense in the vacuum norm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open CyclicSpectrum TopologicalSpace
namespace StandardSpectrum
variable {T : Theory}

theorem countable_tests {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.Regular] [IsFiniteMeasure μ]
    [SeparableSpace (Lp ℂ 2 μ)] :
    ∃ d : ℕ → C(X,ℂ), DenseRange (fun n => ContinuousMap.toLp 2 μ ℂ (d n)) := by
  let L := (ContinuousMap.toLp 2 μ ℂ : C(X,ℂ) →L[ℂ] Lp ℂ 2 μ)
  have h : DenseRange L := ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)
  let Y := Set.range L
  letI : Nonempty Y := ⟨⟨L 0,0,rfl⟩⟩
  have k : DenseRange (Subtype.val : Y → Lp ℂ 2 μ) := by
    rw [DenseRange,Subtype.range_coe]
    exact h
  choose d e using fun n => (denseSeq Y n).property
  refine ⟨d,?_⟩
  change DenseRange (fun n => L (d n))
  simp only [e]
  exact k.comp (denseRange_denseSeq Y) continuous_subtype_val

#print axioms StandardSpectrum.countable_tests
end StandardSpectrum
