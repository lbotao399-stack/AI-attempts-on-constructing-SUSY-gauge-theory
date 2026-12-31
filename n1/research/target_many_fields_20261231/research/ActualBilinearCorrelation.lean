import ActualBilinearBasis

/-! The phase map on actual smeared Target bilinear correlations with one
common parity-block Z. All labels and orders use the same underlying normalized
measure. This identifies original-charge microscopic sources, not an imaginary
proof that the marked continuum hierarchy has already converged. -/
namespace Step17Source.Bilinear
open Paper Matrix Complex MeasureTheory
noncomputable section

/-- The same 2×2 block of the physical Z at a given lattice/period, used
simultaneously for both fields and all word lengths. -/
def originalRenormalizedBilinear {N : ℕ+} (Z : Matrix Paper.Field Paper.Field ℂ)
    (x : Paper.Lattice N) (u : Bool) : Paper.Grassmann N :=
  ∑ v : Bool, Z (.bilinear u) (.bilinear v) • originalCenteredBilinear x v

/-- No bilinear row mixing into strength fields, as required by the physical
parity block. Other Z rows are not constrained by this result. -/
def BilinearBlock (Z : Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ u ρ σ α, Z (.bilinear u) (.strength ρ σ α) = 0

def bilinearEmbedding : Bool ↪ Paper.Field := ⟨Paper.Field.bilinear, fun _ _ h => Paper.Field.bilinear.inj h⟩

/-- Exact row transformation, including both chiral labels and the identity
subtraction of each. -/
theorem phaseMap_renormalizedBilinear {N : ℕ+} (Z : Matrix Paper.Field Paper.Field ℂ)
    (hZ : BilinearBlock Z) (x : Paper.Lattice N) (U : Paper.GaugeField (N*2)) (u : Bool) :
    phaseMap N (∑ m, Z (.bilinear u) m • Paper.latticeField x U m) =
      originalRenormalizedBilinear Z x u := by
  classical
  have hsub : (Finset.univ.map bilinearEmbedding : Finset Paper.Field) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map, map_sum]
    unfold originalRenormalizedBilinear
    apply Finset.sum_congr rfl
    intro v hv
    rw [map_smul]
    exact congrArg (fun q : Paper.Grassmann N => Z (.bilinear u) (.bilinear v) • q)
      (phaseMap_centeredBilinear x U v)
  · intro m hm hnot
    cases m with
    | bilinear v => exfalso; exact hnot (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩)
    | strength ρ σ α => rw [hZ u ρ σ α, zero_smul]

/-- Every actual ordered all-bilinear word has the exact transformed polynomial.
No separation, inversion of overlap or nonzero pointwise Pfaffian needed. -/
theorem phaseMap_bilinearWord {N : ℕ+} {k : ℕ} (Z : Matrix Paper.Field Paper.Field ℂ)
    (hZ : BilinearBlock Z) (x : Fin k → Paper.Lattice N)
    (U : Paper.GaugeField (N*2)) (u : Fin k → Bool) :
    phaseMap N ((List.ofFn fun j => ∑ m, Z (.bilinear (u j)) m • Paper.latticeField (x j) U m).prod) =
      (List.ofFn fun j => originalRenormalizedBilinear Z (x j) (u j)).prod := by
  rw [map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  exact phaseMap_renormalizedBilinear Z hZ _ _ _

/-- Original-charge, centered, renormalized microscopic correlation on exact
literal target positions, spacing quadrature and fine gauge law. -/
def originalBilinearCorrelation {N : ℕ+} {k : ℕ} (a β : ℝ) (c : Paper.SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) (u : Fin k → Bool) (f : (Fin k → Paper.Space) → ℂ) : ℂ :=
  ∑ x : Fin k → Paper.Lattice N, (a:ℂ)^(4*k) * f (fun j => Paper.position a (x j)) *
    (originalIntegral β c (fun _ => (List.ofFn fun j => originalRenormalizedBilinear Z (x j) (u j)).prod) /
      originalIntegral (N:=N) β c (fun _ => 1))

/-- Exact actual Target binding of the convention and normalization on all
ordered powers of the two corrected fields and arbitrary joint tests. This is
strong enough for strict separated products, but does NOT identify arbitrary
coincident tests with the canonical subtracted hierarchy. -/
theorem latticeCorrelation_bilinear_basis {N : ℕ+} {k : ℕ} (a β : ℝ) (c : Paper.SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : BilinearBlock Z) (u : Fin k → Bool)
    (f : (Fin k → Paper.Space) → ℂ) :
    Paper.latticeCorrelation (N:=N) a β c Z (fun j => .bilinear (u j)) f =
      originalBilinearCorrelation (N:=N) a β c Z u f := by
  unfold Paper.latticeCorrelation originalBilinearCorrelation
  apply Finset.sum_congr rfl
  intro x hx
  rw [expectation_phaseMap]
  congr 3
  funext U
  exact phaseMap_bilinearWord Z hZ x U u

/-- `hidentify` for the corrected all-bilinear subfamily reduces to the actual
original-charge microscopic-to-canonical comparison on the SAME normalized
trajectory. This equality cannot remove or weaken the required physical
marked-column/source estimate. It allows that estimate to be formulated in
its original C_o convention without silently changing the target. -/
theorem bilinear_comparison_rewrite {N : ℕ+} {k : ℕ} (a β : ℝ) (c : Paper.SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : BilinearBlock Z) (u : Fin k → Bool)
    (f : (Fin k → Paper.Space) → ℂ) (canonicalEntry : ℂ) :
    Paper.latticeCorrelation (N:=N) a β c Z (fun j => .bilinear (u j)) f - canonicalEntry =
      originalBilinearCorrelation (N:=N) a β c Z u f - canonicalEntry := by
  rw [latticeCorrelation_bilinear_basis a β c Z hZ]

#print axioms phaseMap_renormalizedBilinear
#print axioms phaseMap_bilinearWord
#print axioms latticeCorrelation_bilinear_basis
#print axioms bilinear_comparison_rewrite
end
end Step17Source.Bilinear
