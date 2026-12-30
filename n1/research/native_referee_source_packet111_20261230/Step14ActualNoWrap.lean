import Step14ActualPeriodicSourceShort
import Step14NoWrapKernel
namespace Paper.FixedPeriod
open Set Matrix
open scoped Topology SchwartzMap ContDiff BigOperators
noncomputable section

/-- A profile strictly inside the centered fundamental box has no images on
another copy of that box. This is the exact source comparison used when the
physical periods tend to infinity. -/
theorem periodize_eq_single_of_box (d : ℝ) (hd : 0<d) (l : Paper.Field)
    (f : Profile) (x : Paper.Space)
    (hx : ∀ μ, |x μ| ≤ d/2)
    (hf : ∀ y∈tsupport f, ∀ μ, |y 0 μ|<d/2) :
    periodize d l f x = f (fun _ => x) := by
  apply periodize_eq_single
  intro n hn
  by_contra hnon
  have hs := hf _ (subset_tsupport f hnon)
  obtain ⟨μ,hμ⟩ : ∃ μ, n μ≠0 := by
    by_contra! h
    exact hn (funext h)
  have hh := hs μ
  change |x μ+d*(n μ:ℝ)|<d/2 at hh
  exact (not_lt_of_ge (Paper.APCoverKernel.coordinate_noWrap d (x μ) hd (hx μ) (n μ) hμ)) hh

theorem actual_position_half_bound {N : ℕ+} (a : ℝ) (ha : 0<a)
    (x : Lattice N) (μ : Fin 4) : |position a x μ|≤(N:ℝ)*a/2 := by
  exact Paper.APCoverKernel.centered_lattice_coordinate a ha (x μ)

/-- The literal target source and its periodized extension are exactly equal
for all compact product tests fitting in the centered physical torus. -/
theorem actual_noWrap_source {N : ℕ+} (a β : ℝ) (ha : 0<a) (c : SU2→ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) (k : ℕ) (l : Fin k→Paper.Field)
    (f : Fin k→Profile)
    (hf : ∀ j y, y∈tsupport (f j) → ∀ μ, |y 0 μ|<(N:ℝ)*a/2) :
    periodizedProductSource (N:=N) ((N:ℝ)*a) a β c Z k l f =
    latticeCorrelation (N:=N) a β c Z l (fun y=>∏j,f j (fun _=>y j)) := by
  unfold periodizedProductSource latticeCorrelation
  apply Finset.sum_congr rfl
  intro x hx
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  apply periodize_eq_single_of_box
  · positivity
  · exact actual_position_half_bound a ha (x j)
  · exact fun y hy => hf j y hy

/-- The independent sign periodicity from finite cover reads survives the
same selected cutoff limit, without any nonzero-volume divisor assertion. -/
theorem periodicNorm_of_tendsto {k : ℕ} {ι : Type*} {filter : Filter ι}
    [filter.NeBot] (d : ℝ) (F : ι→(Fin k→Profile)→ℂ)
    (G : (Fin k→Profile)→ℂ)
    (hF : ∀i,PeriodicNorm d (F i))
    (hlim : ∀ f,Filter.Tendsto (fun i=>F i f) filter (𝓝 (G f))) :
    PeriodicNorm d G := by
  intro n f
  apply tendsto_nhds_unique ((hlim _).norm)
  exact (hlim f).norm.congr' (Filter.Eventually.of_forall (fun i=>(hF i n f).symm))

#print axioms periodize_eq_single_of_box
#print axioms actual_position_half_bound
#print axioms actual_noWrap_source
#print axioms periodicNorm_of_tendsto
end
end Paper.FixedPeriod
