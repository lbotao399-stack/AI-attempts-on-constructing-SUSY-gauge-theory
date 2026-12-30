import Paper.Theory

/-! # Step 6: the block transformation -/
namespace Paper
open Matrix Complex MeasureTheory

/-- **Step 6.** (1) The averages of the gauge field and of the gluino over cells of side three are gauge covariant: a
gauge transformation of the fine fields acts on them through its values at the centers of the cells.
(2) Every theory on the fine lattice has a block theory on the coarse lattice. Its measure is the image of the fine
measure, and its value on every bounded measurable observable of the block fields is the fine value.
(3) The steps compose exactly: after `k` steps the value of every observable is its value in the original theory.
(4) Gauge invariance is preserved.
(5) The lattice theory with the overlap operator is such a theory, and it is gauge invariant. -/
theorem step06 {N : ℕ+} :
    (∀ (t : Lattice (N*3*2) → SU2) (U : GaugeField (N*3*2)),
      blockGauge (gaugeTransform t U) = gaugeTransform (t ∘ centerSite) (blockGauge U) ∧
      blockGluino (gaugeTransform t U) * rotate (t ∘ fineSite) = rotate (t ∘ centerSite ∘ fineSite) * blockGluino U) ∧
    (∀ T : Theory (N*3), T.block.measure = T.measure.map blockGauge ∧
      ∀ O : GaugeField (N*2) → Grassmann N, Tame O → T.block.value O = T.value fun U => subst (blockGluino U) (O (blockGauge U))) ∧
    (∀ (k : ℕ) (T : Theory (fine N k)) (O : GaugeField (N*2) → Grassmann N), Tame O → (T.blocks k).value O = T.value (pull O k)) ∧
    (∀ (k : ℕ) (T : Theory (fine N k)), T.Invariant → (T.blocks k).Invariant) ∧
    ∀ (w : Weight N) (cut : Lattice N), (original cut w).Invariant :=
  ⟨fun t U => ⟨blockGauge_covariant t U,blockGluino_covariant t U⟩,fun T => ⟨block_measure T,fun _ h => block_value T h⟩,
    fun k T _ h => blocks_value h k T,fun k T h => blocks_invariant k T h,fun w cut => original_invariant cut w⟩
end Paper
