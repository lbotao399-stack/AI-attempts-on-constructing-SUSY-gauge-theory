import TargetShortDistance.Physical

/-! From fixed-separation matrix estimates to the native two-point clause. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {s : Scales} {a : Running s} {p : ℕ} {A : Array2}

structure EvenBounds (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (a : Running s) (p : ℕ) (A : Array2) : Prop where
  first : ∀ u, Tendsto (fun n => means G j a p n u) atTop (𝓝 (A u))
  square : ∃ D : ℕ → Array4,
    (∀ k u t, Tendsto (fun n => doubles o G j a p k n u t) atTop (𝓝 (D k u t))) ∧
    ∀ u t, Tendsto (fun k => D k u t) atTop (𝓝 (conj (A u) * A t))

theorem EvenBounds.physical_bounds (h : Away G) (b : EvenBounds o G j a p A) :
    Bounds o G s 2 (physical j s p) (contraction a.limitRow A) := by
  obtain ⟨D,f,c⟩ := b.square
  refine bounds_of_limits (L := fun k => both a.limitRow (D k)) ?_ (cluster_conv a c) ?_
  · refine (contraction_conv a (X := means G j a p) b.first).congr' ?_
    filter_upwards [a.good] with n hn
    exact (mean_eq h a j p n hn).symm
  intro k
  refine (diagonal_conv a (Y := doubles o G j a p k) (f k)).congr' ?_
  filter_upwards [a.good] with n hn
  exact (double_eq h o a j p k n hn).symm

theorem EvenBounds.result (h : Away G) (b : EvenBounds o G j a p A)
    (ne : contraction a.limitRow A ≠ 0) : PairClaim o G j := by
  refine ⟨s.r,hi p,lo p,fun n => pack s n (hi p),fun n => pack s n (lo p),_,
    s.pos,s.zero,pair_sep p,pair_reflect p,pair_mass p,
    fun n => packed s n _,fun n => packed s n _,ne,?_⟩
  have r := (b.physical_bounds h).settles (physical_slab j s p)
  unfold physical full pair at r
  simp only [log_square] at r
  exact r

open scoped ComplexOrder

theorem pair_rank (h : Away G) (b : EvenBounds o G j a p A) (d : (gram A).PosDef) :
    PairClaim o G j := b.result h (rank d a.nonzero)

end
end TargetReconstruction.ShortTest
