import TargetWindowComparison.FinitePlane

/-! Recover the physical pair in the average from the actual lattice sequence. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {o' : Ops Label} {s : Scales} {a : Running s} {p : ℕ} {A : Array2}
    {T : Sequence}

theorem FinitePlane.settles (h : FinitePlane T o' a p A) (L : T.converges G j)
    (E : Away G) (H : TargetLabels o o' j) :
    Settles o G (physical j s p) (contraction a.limitRow A) := by
  have m (r : IJ) : Tendsto (fun n => means G j a p n r) atTop (𝓝 (A r)) :=
    ((h.one r).limit L E (pair_order _ _ _)).congr fun n => pair_read _ _ _ _
  have t (r u : IJ) : Tendsto (fun i : ℕ × ℕ => doubles o G j a p i.1 i.2 r u)
      stages (𝓝 (separate A r u)) :=
    ((h.two r u).limit L E (cross_order _ _ _ _ _)).congr fun i => cross_read H _ _ _ _ _
  refine settle_stages (physical_slab j s p) ?_ ?_
  · refine (contraction_conv a (X := means G j a p) m).congr' ?_
    filter_upwards [a.good] with n hn
    exact (mean_eq E a j p n hn).symm
  refine (matrix_limit a (Y := fun i => doubles o G j a p i.1 i.2) t).congr' ?_
  filter_upwards [cutoff.eventually a.good] with r hr
  exact (double_eq E o a j p r.1 r.2 hr).symm

theorem finite_bilinear (L : T.converges G j) (E : Away G) (H : TargetLabels o o' j)
    {c : ℝ} (hc : c ≠ 0)
    (t : ∃ᶠ p in atTop, FinitePlane T o' a p (average2 (freePlane c) p)) :
    PairClaim o G j := by
  obtain ⟨q,k,v⟩ := (t.and_eventually (actual_rank hc a)).exists
  refine ⟨s.r,hi q,lo q,fun n => pack s n (hi q),fun n => pack s n (lo q),_,
    s.pos,s.zero,pair_sep q,pair_reflect q,pair_mass q,
    fun n => packed s n _,fun n => packed s n _,v,?_⟩
  have r := k.settles L E H
  unfold physical full pair at r
  simp only [log_square] at r
  exact r

end
end TargetReconstruction.ShortTest
