import TargetWindowComparison.Mixed

/-! Two successive limits for the two-by-two charged normalization and its reflected square. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {s : Scales} {a : Running s} {c : ℝ}

theorem matrix_limit (a : Running s) {Y : ℕ × ℕ → Array4} {B : Array2}
    (h : ∀ r t, Tendsto (fun i => Y i r t) stages (𝓝 (separate B r t))) :
    Tendsto (fun i => both (a.coeff i.2) (Y i)) stages
      (𝓝 (conj (contraction a.limitRow B) * contraction a.limitRow B)) := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,← factorize]
  apply tendsto_finsetSum
  intro r _
  apply tendsto_finsetSum
  intro t _
  have j (u : IJ) : Tendsto (fun i : ℕ × ℕ => coeff (a.coeff i.2) u) stages
      (𝓝 (coeff a.limitRow u)) := (coeff_conv a u).comp cutoff
  exact ((Complex.continuous_conj.continuousAt.tendsto.comp (j r)).mul (j t)).mul (h r t)

theorem PlaneTests.settles (H : PlaneTests o G j a c) (E : Away G) (p : ℕ) :
    Settles o G (physical j s p) (contraction a.limitRow (average2 (freePlane c) p)) := by
  refine settle_stages (physical_slab j s p) ?_ ?_
  · refine (contraction_conv a (X := means G j a p) (H.mean E p)).congr' ?_
    filter_upwards [a.good] with n hn
    exact (mean_eq E a j p n hn).symm
  refine (matrix_limit a (Y := fun i => doubles o G j a p i.1 i.2) (H.doubled E p)).congr' ?_
  filter_upwards [cutoff.eventually a.good] with r hr
  exact (double_eq E o a j p r.1 r.2 hr).symm

theorem PlaneTests.bilinear (H : PlaneTests o G j a c) (E : Away G) (hc : c ≠ 0) :
    PairClaim o G j := by
  obtain ⟨p,hp⟩ := (actual_rank hc a).exists
  refine ⟨s.r,hi p,lo p,fun n => pack s n (hi p),fun n => pack s n (lo p),_,
    s.pos,s.zero,pair_sep p,pair_reflect p,pair_mass p,
    fun n => packed s n _,fun n => packed s n _,hp,?_⟩
  have r := H.settles E p
  unfold physical full pair at r
  simp only [log_square] at r
  exact r

end
end TargetReconstruction.ShortTest
