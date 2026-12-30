import CanonicalWords

/-!
# Vacuum normalization from the actual Target lattice functional

The denominator hypothesis is explicit. In particular, totalized division by
zero in `Paper.expectation` is NOT mistaken for normalization. The zero-point
joint test is exactly `Canonical.emptyTest`, not an arbitrary chosen label.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace Step19Prep
open Step18.Canonical

/-- A nonzero signed partition function normalizes the actual Target unit. -/
theorem target_expectation_unit {N : ℕ+} (β : ℝ) (c : Paper.SU2 → ℝ)
    (hden : Paper.latticeIntegral (N := N) β c (fun _ => 1) ≠ 0) :
    Paper.expectation (N := N) β c (fun _ => 1) = 1 := by
  exact div_self hden

/-- All spacing, field renormalization and finite-lattice summation factors of
the true empty word cancel without any assumption that a spacing is nonzero. -/
theorem target_empty_correlation {N : ℕ+} (a β : ℝ) (c : Paper.SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ)
    (hden : Paper.latticeIntegral (N := N) β c (fun _ => 1) ≠ 0) :
    Paper.latticeCorrelation (N := N) a β c Z Fin.elim0 emptyTest = 1 := by
  simp [Paper.latticeCorrelation, emptyTest, Paper.expectation, hden]
  rfl

/-- The canonical zero-point source is normalized by the same cutoff limit as
the other correlations. This does not prove the denominator supplier or that
this convergence hypothesis follows from earlier construction modules. -/
theorem canonical_unit_of_target_limit
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (c : Paper.SU2 → ℝ)
    (Z : ℕ → Matrix Paper.Field Paper.Field ℂ) (unit : ℂ)
    (hden : ∀ n, Paper.latticeIntegral (N := N n) (β n) c (fun _ => 1) ≠ 0)
    (hlim : Tendsto (fun n => Paper.latticeCorrelation (N := N n)
      (a n) (β n) c (Z n) Fin.elim0 emptyTest) atTop (𝓝 unit)) : unit = 1 := by
  have he : (fun n => Paper.latticeCorrelation (N := N n)
      (a n) (β n) c (Z n) Fin.elim0 emptyTest) = (fun _ : ℕ => (1 : ℂ)) := by
    funext n
    exact target_empty_correlation (a n) (β n) c (Z n) (hden n)
  rw [he] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

#print axioms target_expectation_unit
#print axioms target_empty_correlation
#print axioms canonical_unit_of_target_limit
end Step19Prep
