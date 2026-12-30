import Paper.Wilson

/-! # Step 6: the block transformation -/
namespace Paper
open Matrix Complex MeasureTheory

/-- **Step 6.** A theory consists of a finite measure on gauge fields and, for each gauge field, a linear functional on
the Grassmann algebra of the gluino. `Tame` observables are bounded and measurable.
(1) The averages of the gauge field and of the gluino over cells of side three are gauge covariant: a gauge
transformation of the fine fields acts on them through its values at the centers of the cells.
(2) Every theory on the fine lattice has a block theory on the coarse lattice. Its measure is the image of the fine
measure, and its value on every observable of the block fields is the fine value.
(3) The steps compose exactly: after `k` steps the value of every observable is its value in the original theory.
(4) Gauge invariance is preserved.
(5) The lattice theory of the target theorem is such a theory, and it is gauge invariant.
(6) So is the theory of the field `σ = λ + ξ`, where `ξ` is Gaussian and independent at each site. Up to a constant, its
values are those of the lattice theory for the averages over `ξ`, and the average of `1` is `1`. -/
theorem step06 {N : ℕ+} :
    (∀ (t : Lattice (N*3*2) → SU2) (U : GaugeField (N*3*2)),
      blockGauge (gaugeTransform t U) = gaugeTransform (t ∘ centerSite) (blockGauge U) ∧
      blockGluino (gaugeTransform t U) * rotate (t ∘ fineSite) = rotate (t ∘ centerSite ∘ fineSite) * blockGluino U) ∧
    (∀ T : Theory (N*3), T.block.measure = T.measure.map blockGauge ∧
      ∀ O : GaugeField (N*2) → Grassmann N, Tame O → T.block.value O = T.value fun U => subst (blockGluino U) (O (blockGauge U))) ∧
    (∀ (k : ℕ) (T : Theory (fine N k)) (O : GaugeField (N*2) → Grassmann N), Tame O → (T.blocks k).value O = T.value (pull O k)) ∧
    (∀ (k : ℕ) (T : Theory (fine N k)), T.Invariant → (T.blocks k).Invariant) ∧
    ((∀ (w : Weight N) (cut : Lattice N), (lattice cut w).Invariant) ∧
      ∀ (β : ℝ) (c : SU2 → ℝ) (h : IsCutoff c) O,
        (lattice (fun _ => ((N.val/2 : ℕ) : ZMod N.val)) (wilsonFamily N β h)).value O = latticeIntegral β c O) ∧
    ((∀ (w : Weight N) (cut : Lattice N), (original cut w).Invariant) ∧
      ∃ (c : ℂ) (E : Grassmann N →ₗ[ℂ] Grassmann N), c ≠ 0 ∧ E 1 = 1 ∧ ∀ (cut : Lattice N) (w : Weight N) O,
        (original cut w).value O = c * (lattice cut w).value fun U => E (O U)) :=
  ⟨fun t U => ⟨blockGauge_covariant t U,blockGluino_covariant t U⟩,fun T => ⟨block_measure T,fun _ h => block_value T h⟩,
    fun k T _ h => blocks_value h k T,fun k T h => blocks_invariant k T h,
    ⟨fun w cut => lattice_invariant cut w,fun β c h O => lattice_value β c (wilsonFamily N β h) rfl O⟩,
    fun w cut => original_invariant cut w,original_lattice⟩
end Paper
