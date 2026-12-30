import SmearedWard
import Mixing

/-!
# Testing a common current on the actual lattice
Each probe is a finite sum of ordered-word insertions. The test at the
current site may depend on every external site and label, so the probe can
include a joint smearing and all lattice quadrature factors.
-/
namespace Paper.SmearedWard
open Matrix Complex MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {N : ℕ+}

structure Probe (N : ℕ+) where
  size : ℕ
  labels : Fin size → List (Lattice N × Field)
  spin : Fin size → Fin 4
  test : Fin size → Lattice N → ℂ
  away : ∀ i, ∀ p ∈ labels i, test i p.1 = 0

/-- Evaluate a separated probe on the true, normalized breaking insertion. -/
def residual (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (Z : Matrix Field Field ℂ)
    (a b z y : ℂ) (p : Probe N) : ℂ :=
  ∑ i, ∑ x, p.test i x * expectation β c (fun U =>
    word Z (p.labels i) U * remainder β (wilsonFamily N β hc) a b z y x (p.spin i) U)

/-- Evaluate a current against forward differences. -/
def reading (β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (z y : ℂ) (p : Probe N) : ℂ :=
  ∑ i, ∑ μ, ∑ x, (p.test i (x + unitStep μ) - p.test i x) *
    expectation β c (fun U => word Z (p.labels i) U * mixed z y x μ (p.spin i) U)

private theorem split (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (z y : ℂ)
    (x : Lattice N) (μ α : Fin 4) {O : GaugeField (N*2) → Grassmann N} (hO : Smooth O) :
    expectation β c (fun U => O U * mixed z y x μ α U) =
    z * expectation β c (fun U => O U * mixed 1 0 x μ α U) +
    y * expectation β c (fun U => O U * mixed 0 1 x μ α U) := by
  let w := wilsonFamily N β hc
  let J := fun z y => integrand (opposite N) w fun U => O U * mixed z y x μ α U
  have ij : ∀ z y, Integrable (J z y) (gaugeMeasure (N*2)) := fun z y =>
    integrand_integrable _ _ (hO.mul (mixed_smooth z y x μ α)).tame
  have e : J z y = fun U => z * J 1 0 U + y * J 0 1 U := by
    funext U
    simp only [J, integrand, mixed, one_smul, zero_smul, zero_add, add_zero, mul_add,
      map_add, mul_smul_comm, map_smul, smul_eq_mul]
    ring
  have f : ∀ u v, expectation β c (fun U => O U * mixed u v x μ α U) =
      (∫ U, J u v U ∂gaugeMeasure (N*2)) / latticeIntegral (N:=N) β c (fun _ => 1) :=
    fun _ _ => rfl
  rw [f, f, f, e, integral_add ((ij 1 0).const_mul z) ((ij 0 1).const_mul y),
    integral_const_mul, integral_const_mul, add_div, mul_div_assoc, mul_div_assoc]

/-- Neither variation coefficient can change any separated reading. -/
theorem residual_eq (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (Z : Matrix Field Field ℂ)
    (a b z y : ℂ) (p : Probe N) :
    residual β hc Z a b z y p = z * reading β c Z 1 0 p + y * reading β c Z 0 1 p := by
  have h : residual β hc Z a b z y p = reading β c Z z y p :=
    Finset.sum_congr rfl fun i _ =>
      separated β hc a b z y (p.spin i) Z (p.labels i) (p.test i) (p.away i)
  rw [h]
  simp only [reading, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun x _ => ?_
  rw [split β hc z y x μ (p.spin i) (smooth_word Z (p.labels i))]
  ring

/-- A criterion for one sequence of mixing coefficients for a prescribed
nonzero first coefficient and any fixed variation coefficients. No regularity
of that fit or estimate on the two columns is assumed or asserted. -/
theorem common_mixing {P : ℕ → Type*} [∀ n, Fintype (P n)] {period : ℕ → ℕ+}
    (probes : ∀ n, P n → Probe (period n)) (β : ℕ → ℝ)
    {c : SU2 → ℝ} (hc : IsCutoff c) (Z : ℕ → Matrix Field Field ℂ)
    (a b : ℕ → ℂ) (z : ℕ → ℂˣ) :
    (∃ (y : ℕ → ℂ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      ∀ n, 0 ≤ ε n ∧ ∀ p, ‖residual (β n) hc (Z n) (a n) (b n) (z n) (y n) (probes n p)‖ ≤ ε n) ↔
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 ≤ ε n ∧
      WardMixing.Tests (fun p => reading (β n) c (Z n) 1 0 (probes n p))
        (fun p => reading (β n) c (Z n) 0 1 (probes n p)) (z n) (ε n)) := by
  simp only [residual_eq]
  exact WardMixing.vanishing _ _ _

/-- All fixed profiles, with no countability restriction. A and B are
the two measured columns, pinned by equality to the actual lattice readings.
Y is the required limiting coefficient of the second current. -/
theorem fixed_profiles {P : Type*} {period : ℕ → ℕ+}
    (probes : ∀ n, P → Probe (period n)) (β : ℕ → ℝ)
    {c : SU2 → ℝ} (hc : IsCutoff c) (Z : ℕ → Matrix Field Field ℂ)
    (a b : ℕ → ℂ) (z : ℕ → ℂˣ) (Y : ℂ) (q : P)
    (A B : ℕ → P → ℂ)
    (ha : ∀ n p, A n p = reading (β n) c (Z n) 1 0 (probes n p))
    (hb : ∀ n p, B n p = reading (β n) c (Z n) 0 1 (probes n p))
    (nz : ∀ᶠ n in atTop, B n q ≠ 0)
    (inv : ∃ C : ℝ, ∀ᶠ n in atTop, ‖(B n q)⁻¹‖ ≤ C)
    (ratio : ∀ p, ∃ C : ℝ, ∀ᶠ n in atTop, ‖B n p / B n q‖ ≤ C) :
    (∃ y : ℕ → ℂ, Tendsto y atTop (𝓝 Y) ∧
      ∀ p, Tendsto (fun n => residual (β n) hc (Z n) (a n) (b n) (z n) (y n) (probes n p))
        atTop (𝓝 0)) ↔
    Tendsto (fun n => -((z n : ℂ) * A n q) / B n q) atTop (𝓝 Y) ∧
      ∀ p, Tendsto (fun n => (z n : ℂ) * (A n p * B n q - A n q * B n p) / B n q)
        atTop (𝓝 0) := by
  simp only [residual_eq, ← ha, ← hb]
  exact WardMixing.pointwise A B (fun n => z n) Y q nz inv ratio

end
end Paper.SmearedWard
