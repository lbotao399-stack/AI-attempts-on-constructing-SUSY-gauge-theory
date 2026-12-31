import TargetShortDistance.Distance
import TargetReconstruction.AverageInputs

/-! Pass the native interaction clause through the average theorem for every decomposition. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

theorem sectors {T : Theory V} {W : Wightman o T} {S : Type} [MeasurableSpace S]
    {P : Measure S} {F : S → Theory V} (hc : Continues T G) (dec : Decomposes o T W P F)
    (h : Away G) (H : Data o G j) :
    ∀ᵐ u ∂P, LogarithmicPair ((F u).seen j) ∧ WickDefect ((F u).seen j) :=
  interactionFromAverage V o G j T W hc (short h H) S P F dec

theorem interacting {T : Theory V} {W : Wightman o T} {S : Type} [MeasurableSpace S]
    {P : Measure S} {F : S → Theory V} (hc : Continues T G) (dec : Decomposes o T W P F)
    (h : Away G) (H : Data o G j)
    (w : ∀ᵐ u ∂P, IsWightman ((F u).seen j)) :
    ∀ᵐ u ∂P, Interacting ((F u).seen j) := by
  filter_upwards [sectors hc dec h H,w] with u e i
  exact interactionFromPair _ i e.1 e.2

/-- The remaining hypotheses of the average theorem appear individually.
They include the lattice limit for all labels and the vacuum upper bound. -/
theorem root {o' : Ops (Field → ℂ)} {d : Fin 4 → Module.End ℂ V}
    {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ} {c : SU2 → ℝ} {N : ℕ → ℕ → ℕ+}
    {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (span : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤)
    (limit : LatticeLimit G j c N a β Z) (E : Euclidean o G)
    (label : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (H : Data o G j) : Paper.SuperYangMills :=
  superYangMills_of_averageInputs {
    V := V, o := o, o' := o', j := j, d := d, δ := δ, z := z, y := y, w := w,
    G := G, c := c, N := N, a := a, β := β, Z := Z,
    countable := span, limit := limit, euclidean := E, labels := label, laws := laws,
    flux := flux, interaction := short (away E) H }

#print axioms TargetReconstruction.ShortTest.root

end
end TargetReconstruction.ShortTest
