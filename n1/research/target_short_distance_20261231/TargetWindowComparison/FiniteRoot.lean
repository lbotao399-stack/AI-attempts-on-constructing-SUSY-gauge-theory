import TargetWindowComparison.FiniteLimits
import TargetWindowComparison.FiniteOdd
import TargetWindowComparison.Points

/-! Short-distance tests expressed solely through the cutoff correlations. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

/-- Only finite labels, matrices, windows and the original finite-volume
integrals are used here. The two families may use different subsequences
of widths, and do not postulate a continuum theory, sector or field. -/
structure LatticeTests (T : Sequence) (o' : Ops Label) where
  s : Scales
  a : Running s
  Z : Rotation
  b : ℂ
  c : ℝ
  hb : b ≠ 0
  hc : c ≠ 0
  even : ∃ᶠ p in atTop, FinitePlane T o' a p (average2 (freePlane c) p)
  odd : ∃ᶠ p in atTop, FiniteFour T o' s Z b c p

variable {T : Sequence} {o' : Ops Label}

theorem lattice_short (L : T.converges G j) (E : Away G) (H : TargetLabels o o' j)
    (x : LatticeTests T o') : ShortDistance o G j :=
  ⟨finite_bilinear L E H x.hc x.even,finite_defect L E H x.hb x.hc x.odd⟩

theorem lattice_root {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤)
    (L : T.converges G j) (E : Euclidean o G)
    (label : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (X : LatticeTests T o') : Paper.SuperYangMills :=
  superYangMills_of_averageInputs {
    V := V, o := o, o' := o', j := j, d := d, δ := δ, z := z, y := y, w := w,
    G := G, c := T.c, N := T.N, a := T.a, β := T.β, Z := T.Z,
    countable := span, limit := L, euclidean := E, labels := label, laws := laws,
    flux := flux, interaction := lattice_short L (away E) label X }

#print axioms TargetReconstruction.ShortTest.lattice_short
#print axioms TargetReconstruction.ShortTest.lattice_root

end
end TargetReconstruction.ShortTest
