import Paper.Partition

/-! # Step 3: the finite functional -/
namespace Paper
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- **Step 3.** `Regular U` says that the plaquettes of the fermion links are close to one.
(1) The matrix `C D_m` is antisymmetric.
(2) With the orientation fixed by `Pf C`, its Pfaffian is positive for `0 < m ≤ 1` and nonnegative at `m = 0`.
(3) In the target theorem the gauge field is regular wherever the weight does not vanish, and the denominator of the expectation
values is a positive number times the fixed constant `massIntegral N ≠ 0`.
(4) Every bounded measurable observable has a finite integral, also at gauge fields with zero modes. Observables are polynomials
in the gluino, so this contains all source coefficients. -/
theorem step03 {N : ℕ+} :
    (∀ (cut : Lattice N) U m, Regular U → (onSpin chargeConj * massive cut U m)ᵀ = -(onSpin chargeConj * massive cut U m)) ∧
    ((∀ (cut : Lattice N) U m, Regular U → 0 < m → m ≤ 1 → 0 < pfaffian (pairs N) (onSpin chargeConj * massive cut U m) / pfaffian (pairs N) (onSpin chargeConj)) ∧
      ∀ (cut : Lattice N) U, Regular U → 0 ≤ pfaffian (pairs N) (onSpin chargeConj * overlap cut U) / pfaffian (pairs N) (onSpin chargeConj)) ∧
    (∀ (β : ℝ) (c : SU2 → ℝ), IsCutoff c → (∀ U : GaugeField (N*2), wilsonWeight β c U ≠ 0 → Regular (fermionLinks U)) ∧
      0 < latticeIntegral (N:=N) β c (fun _ => 1) / massIntegral N ∧ massIntegral N ≠ 0) ∧
    ∀ (β : ℝ) (c : SU2 → ℝ), IsCutoff c → ∀ O : GaugeField (N*2) → Grassmann N, Tame O →
      Integrable (fun U => wilsonWeight β c U * berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U)) (gaugeMeasure (N*2)) := by
  refine ⟨fun cut U m h => massive_skew cut U h m,⟨fun cut U m h a b => ?_,fun cut U h => ?_⟩,fun β c h => ⟨fun U => (wilsonFamily N β h).regular U,?_,mass_ne⟩,
    fun β c h O t => (lattice (opposite N) (wilsonFamily N β h)).integrable_tame t⟩
  · have := gluino_pos cut U h a b
    unfold gluinoIntegral at this; rwa [add_zero] at this
  · have := gluino_nonneg cut U h
    unfold gluinoIntegral at this; rwa [add_zero,massless] at this
  · rw [partition_function β h,mul_div_assoc,div_self mass_ne,mul_one]
    exact (finite_functional (opposite N) (wilsonFamily N β h)).2.2.2.1
end Paper
