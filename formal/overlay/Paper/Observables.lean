import Paper.Physical
import Paper.Contact

/-! # The fields in the target give actual integrals

Every summand of the smeared correlation is integrable. This applies to an arbitrary
matrix of field coefficients, arbitrary multiplicity and repeated sites. -/

namespace Paper
open Matrix Complex MeasureTheory
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

lemma smooth_ordered {ι : Type} {F : ι → GaugeField (N*2) → Grassmann N}
    (h : ∀ i, Smooth (F i)) (l : List ι) :
    Smooth fun U => (l.map fun i => F i U).prod := by
  induction l with
  | nil => exact smooth_const _
  | cons i l ih => exact (h i).mul ih

/-- Ordered products of the renormalized lattice fields in the target. -/
theorem fields_smooth (Z : Matrix Field Field ℂ) {k : ℕ} (l : Fin k → Field)
    (x : Fin k → Lattice N) :
    Smooth fun U => (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod := by
  let F : Fin k → GaugeField (N*2) → Grassmann N :=
    fun j U => ∑ m, Z (l j) m • latticeField (x j) U m
  have h (j) : Smooth (F j) :=
    Smooth.sum _ fun m => (field_smooth (x j) m).map (Z (l j) m • LinearMap.id)
  simpa only [List.map_ofFn,Function.comp_def,id_eq,F] using smooth_ordered h (List.ofFn id)

/-- In particular, the numerator of every target summand is an integrable function. -/
theorem fields_integrable (β : ℝ) (hc : IsCutoff c) (Z : Matrix Field Field ℂ) {k : ℕ}
    (l : Fin k → Field) (x : Fin k → Lattice N) :
    Integrable (fun U => wilsonWeight β c U *
      berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) *
        (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod)) (gaugeMeasure (N*2)) :=
  integrand_integrable (opposite N) (wilsonFamily N β hc) (fields_smooth Z l x).tame

/-- The vacuum normalization in the zero-point test is exactly one. -/
theorem expectation_one (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    expectation (N:=N) β c (fun _ => 1) = 1 :=
  div_self (latticeIntegral_one_ne N β hc)

/-- The supersymmetry identity with the normalized expectation of the target.
The denominator is nonzero for this same cutoff, volume and coupling. -/
theorem normalized_identity (β : ℝ) (h : IsCutoff c) (x : Lattice N) (α : Fin 4)
    (O : GaugeField (N*2) → Grassmann N) (hO : Smooth O) :
    latticeIntegral (N:=N) β c (fun _ => 1) ≠ 0 ∧
    expectation β c (variation β x α O) =
      β/4 * ∑ μ, (expectation β c (fun U => O U * current x μ α U) -
        expectation β c (fun U => O U * current (x - unitStep μ) μ α U)) +
      expectation β c (fun U => O U * breaking β (wilsonFamily N β h) x α U) := by
  refine ⟨latticeIntegral_one_ne N β h,?_⟩
  simp only [expectation,(step24 (N:=N)).1 β c h x α O hO,add_div,mul_div_assoc,
    Finset.sum_div,sub_div]

end
end Paper
