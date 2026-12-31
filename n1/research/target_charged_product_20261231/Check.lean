import TargetChargedProduct.Application
import TargetChargedProduct.Sharpness
import TargetShortDistance.Witness

/-! Reading the charged-column estimates in the unchanged short-distance and target types. -/

namespace ColumnAudit
open TargetReconstruction TargetReconstruction.ShortTest TargetReconstruction.ShortTest.Charged
open Paper Filter MeasureTheory
open scoped Topology

example (S : Schedule) : Tendsto (fun n => S.β n / logSize S.s n) atTop (𝓝 slope) :=
  S.asymptotic

example (S : Schedule) :
    ∃ D : Plane, D.det ≠ 0 ∧
      Tendsto (normalizedProduct (converted S.s.r S.h S.M) S.β) atTop (𝓝 D) :=
  S.limiting

example {S : Schedule} (Y : Selection S) :
    ∃ D : Plane, D.det ≠ 0 ∧ Tendsto Y.matrix atTop (𝓝 D) := Y.invertible_limit

example {S : Schedule} (Y : Selection S) (n : ℕ) (i k : Fin 2) :
    block Y.run n i k = reading S.s.r S.M Y.E (Y.q n) i k := Y.entry n i k

example :
    (∀ n, price n / logSize exampleScales n = slope) ∧
    (∀ u, drift price (plusEntry+offEntry) u = 0) ∧
    Tendsto exampleBlock atTop (𝓝 1) ∧
    (∀ q : ℕ → ℕ, Tendsto q atTop atTop → ∀ D : Plane,
      Tendsto (normalizedProduct exampleBlock price ∘ q) atTop (𝓝 D) → D.det = 0) :=
  ⟨scalar_insufficient.1,scalar_insufficient.2.2.1,
    scalar_insufficient.2.2.2.1,scalar_insufficient.2.2.2.2.2⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {j : Label →ₗ[ℂ] V}

example {S : Schedule} (Y : Selection S) {b : ℂ} {c : ℝ} {Z : Rotation}
    (E : Away G) (hb : b ≠ 0) (hc : c ≠ 0) (d : Profiles o G j Y c)
    (h : FourTests o G j Y.scales Z b c) : ShortDistance o G j :=
  point_result Y E hb hc d h

example {S : Schedule} (Y : Selection S) {T : ShortTest.Sequence} {o' : Ops Label}
    {b : ℂ} {c : ℝ} {Z : Rotation}
    (L : T.converges G j) (E : Away G) (H : TargetLabels o o' j)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (d : ∃ᶠ p in atTop, Readings T o' Y p (average2 (freePlane c) p))
    (h : ∃ᶠ p in atTop, FiniteFour T o' Y.scales Z b c p) :
    ShortDistance o G j :=
  lattice_result Y L E H hb hc d h

example {S : Schedule} (Y : Selection S) {T : ShortTest.Sequence} {o' : Ops Label}
    {b : ℂ} {c : ℝ} {Z : Rotation} {d : Fin 4 → Module.End ℂ V}
    {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤)
    (L : T.converges G j) (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (f : ∃ᶠ p in atTop, Readings T o' Y p (average2 (freePlane c) p))
    (g : ∃ᶠ p in atTop, FiniteFour T o' Y.scales Z b c p) : Paper.SuperYangMills :=
  schedule_root Y span L E H laws flux hb hc f g

end ColumnAudit
