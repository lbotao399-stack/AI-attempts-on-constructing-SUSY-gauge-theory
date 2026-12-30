import EvcClaim

/-!
# Extending residual regulator masses off a selected subgrid
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

open Function

def fillMass (p c : ℕ → ℕ) (m : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  extend p (fun i => extend c (m i) 0) 0

theorem fillMass_at {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c)
    (m : ℕ → ℕ → ℝ) (i N : ℕ) : fillMass p c m (p i) (c N) = m i N := by
  rw [fillMass,hp.injective.extend_apply,hc.injective.extend_apply]

theorem fillMass_nonneg {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c)
    (m : ℕ → ℕ → ℝ) (h : ∀ i N, 0 ≤ m i N) (i N : ℕ) : 0 ≤ fillMass p c m i N := by
  by_cases hi : ∃ j, p j = i
  · obtain ⟨j,rfl⟩ := hi
    by_cases hn : ∃ k, c k = N
    · obtain ⟨k,rfl⟩ := hn
      rw [fillMass_at hp hc]
      exact h j k
    rw [fillMass,hp.injective.extend_apply,extend_apply' _ _ _ hn]
    exact le_rfl
  rw [fillMass,extend_apply' _ _ _ hi]
  exact le_rfl

theorem fillMass_limit {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c)
    (m : ℕ → ℕ → ℝ) (t : Trajectory) (K : ℕ)
    (h : ∀ i, Tendsto (fun N => m i N / t.a (c N) * t.β (p i) (c N) ^ K) atTop (𝓝 0))
    (i : ℕ) :
    Tendsto (fun N => fillMass p c m i N / t.a N * t.β i N ^ K) atTop (𝓝 0) := by
  by_cases hi : ∃ j, p j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [tendsto_def]
    intro S hS
    obtain ⟨k,hk⟩ := eventually_atTop.1 ((h j).eventually hS)
    filter_upwards [eventually_ge_atTop (c k)] with N hN
    by_cases hn : ∃ l, c l = N
    · obtain ⟨l,rfl⟩ := hn
      simp only [mem_preimage,fillMass_at hp hc]
      exact hk l (hc.le_iff_le.mp hN)
    simpa only [mem_preimage,fillMass,hp.injective.extend_apply,extend_apply' _ _ _ hn,
      Pi.zero_apply,zero_div,zero_mul] using mem_of_mem_nhds hS
  simpa only [fillMass,extend_apply' _ _ _ hi,Pi.zero_apply,zero_div,zero_mul] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))

#print axioms SourcedLimits.fillMass
#print axioms SourcedLimits.fillMass_at
#print axioms SourcedLimits.fillMass_nonneg
#print axioms SourcedLimits.fillMass_limit
end SourcedLimits
