import TargetChargedProduct.Result

/-! The standard reconstruction root, with the normalization obtained from the ordered source columns. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {j : (Field → ℂ) →ₗ[ℂ] V}

theorem schedule_root {S : Schedule} (Y : Selection S) {T : Sequence} {o' : Ops Label}
    {b : ℂ} {c : ℝ} {Z : Rotation} {d : Fin 4 → Module.End ℂ V}
    {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (L : T.converges G j) (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (f : ∃ᶠ p in atTop, Readings T o' Y p (average2 (freePlane c) p))
    (g : ∃ᶠ p in atTop, FiniteFour T o' Y.scales Z b c p) : Paper.SuperYangMills := by
  obtain ⟨u⟩ := tests Y hb hc f g
  exact lattice_root span L E H laws flux u

#print axioms TargetReconstruction.ShortTest.Charged.schedule_root

end
end TargetReconstruction.ShortTest.Charged
