import Paper.SmallPatches
import Paper.Observables
import Paper.HardWeight

/-! # Absolute source coefficients and the normalized probability of the full sharp set -/

namespace Paper.Occupied
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- Absolute Berezin coefficients of the very words in latticeCorrelation.
There is no lower bound assumed for their signed integrals. -/
theorem physical_cost {c : SU2 → ℝ} (hc : IsCutoff c) :
    ∃ r : ℝ, 0 < r ∧ ∀ β t : ℝ, 0 ≤ β → 0 < t → t ≤ r →
    ∀ N : ℕ+, ∀ (Z : Matrix Field Field ℂ) {k : ℕ} (l : Fin k → Field) (y : Fin k → Lattice N),
      let F := fun U : GaugeField (N*2) =>
        ‖(wilsonWeight β c U : ℂ) * berezin
          (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) *
            (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (y j) U m).prod)‖
      (1 + Real.exp (-(48*β*t^2))/64)^(N.val^4) *
        (∫ U in hardSet (N*2) t, F U ∂gaugeMeasure (N*2)) ≤
        ∫ U, F U ∂gaugeMeasure (N*2) := by
  obtain ⟨r,u,b⟩ := weighted_cost hc
  refine ⟨r,u,fun β t p v w N Z k l y => ?_⟩
  let A := fun U : GaugeField (N*2) =>
    ‖berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) *
      (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (y j) U m).prod)‖
  intro F
  have e : F = fun U => wilsonWeight β c U * A U := by
    funext U
    unfold F A
    rw [norm_mul,Complex.norm_of_nonneg (Wilson.nonnegative hc.nonneg _ U)]
  rw [e]
  apply b β t p v w N A (fun _ => norm_nonneg _)
  · intro x s U
    unfold A
    rw [move_links,move_word]
  rw [← e]
  exact (fields_integrable β hc Z l y).norm

/-- The oriented density. The value is zero off the support of the
smooth cutoff, including at any inadmissible gauge background. -/
def vacuumDensity (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) : ℝ :=
  wilsonWeight β c U * (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re

theorem vacuum_real (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (U : GaugeField (N*2)) :
    (vacuumDensity β c U : ℂ) =
      (wilsonWeight β c U : ℂ) * gluinoIntegral (opposite N) (fermionLinks U) 0 0 := by
  unfold vacuumDensity
  by_cases z : wilsonWeight β c U = 0
  · simp [z]
  rw [Complex.ofReal_mul,Complex.conj_eq_iff_re.mp (gluino_real (opposite N) _
    ((wilsonFamily N β hc).regular U z) 0)]

theorem vacuum_nonneg (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (U : GaugeField (N*2)) :
    0 ≤ vacuumDensity β c U := by
  unfold vacuumDensity
  by_cases z : wilsonWeight β c U = 0
  · simp [z]
  exact mul_nonneg (Wilson.nonnegative hc.nonneg β U) (Complex.le_def.mp
    (gluino_nonneg (opposite N) _ ((wilsonFamily N β hc).regular U z))).1

theorem vacuum_mass (N : ℕ+) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) :
    Integrable (fun U => vacuumDensity β c U) (gaugeMeasure (N*2)) ∧
      0 < ∫ U, vacuumDensity β c U ∂gaugeMeasure (N*2) := by
  have z := (finite_functional (opposite N) (wilsonFamily N β hc)).2.2.2
  have q : (fun U : GaugeField (N*2) =>
      ((wilsonFamily N β hc).density U : ℂ) * 1 * gluinoIntegral (opposite N) (fermionLinks U) 0 0) =
      fun U => (vacuumDensity β c U : ℂ) := by
    funext U
    rw [mul_one,vacuum_real β hc]
    rfl
  have h := z.2 0 0 (fun _ => 1) continuous_const
  have t := z.1
  unfold functional at t
  rw [q] at h t
  rw [integral_complex_ofReal] at t
  exact ⟨h.re,(Complex.lt_def.mp t).1⟩

theorem vacuum_event (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {S : Set (GaugeField (N*2))} (h : MeasurableSet S) :
    expectation β c (S.indicator (fun _ => (1 : Grassmann N))) =
      (↑((∫ U in S, vacuumDensity β c U ∂gaugeMeasure (N*2)) /
        (∫ U, vacuumDensity β c U ∂gaugeMeasure (N*2))) : ℂ) := by
  have E (T : Set (GaugeField (N*2))) (m : MeasurableSet T) :
      latticeIntegral β c (T.indicator (fun _ => (1 : Grassmann N))) =
      (↑(∫ U in T, vacuumDensity β c U ∂gaugeMeasure (N*2)) : ℂ) * massIntegral N := by
    rw [latticeIntegral,← integral_indicator m,← integral_complex_ofReal,← integral_mul_const]
    apply integral_congr_ae
    refine ae_of_all _ fun U => ?_
    dsimp only
    by_cases z : U ∈ T
    · rw [Set.indicator_of_mem z,Set.indicator_of_mem z,mul_one,vacuum_real β hc]
      exact masked_vacuum _ (wilsonFamily N β hc).regular U
    simp [z]
  have q := E Set.univ MeasurableSet.univ
  rw [Set.indicator_univ,setIntegral_univ] at q
  rw [expectation,E _ h,q,mul_div_mul_right _ _ mass_ne,Complex.ofReal_div]

theorem vacuum_cost {c : SU2 → ℝ} (hc : IsCutoff c) :
    ∃ r : ℝ, 0 < r ∧ ∀ β t : ℝ, 0 ≤ β → 0 < t → t ≤ r →
    ∀ N : ℕ+, (1 + Real.exp (-(48*β*t^2))/64)^(N.val^4) *
      (∫ U in hardSet (N*2) t, vacuumDensity β c U ∂gaugeMeasure (N*2)) ≤
      ∫ U, vacuumDensity β c U ∂gaugeMeasure (N*2) := by
  obtain ⟨r,u,b⟩ := weighted_cost hc
  refine ⟨r,u,fun β t p v w N => ?_⟩
  let A := fun U : GaugeField (N*2) =>
    |(gluinoIntegral (opposite N) (fermionLinks U) 0 0).re|
  have e : (fun U : GaugeField (N*2) => vacuumDensity β c U) =
      fun U => wilsonWeight β c U * A U := by
    funext U
    unfold A vacuumDensity
    by_cases z : wilsonWeight β c U = 0
    · simp [z]
    rw [abs_of_nonneg (show 0 ≤ (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re
      from (Complex.le_def.mp (gluino_nonneg (opposite N) _
        ((wilsonFamily N β hc).regular U z))).1)]
  have h := b β t p v w N A (fun U => abs_nonneg _) (fun x s U => by
    unfold A; rw [move_links])
  rw [← e] at h
  exact h (vacuum_mass N β hc).1

/-- For the actual normalized theory, test the characteristic function
of the complete closed plaquette set. -/
theorem smooth_hard_probability {c : SU2 → ℝ} (hc : IsCutoff c) :
    ∃ r : ℝ, 0 < r ∧ ∀ β t : ℝ, 0 ≤ β → 0 < t → t ≤ r →
    ∀ N : ℕ+,
      ‖expectation β c ((hardSet (N*2) t).indicator (fun _ => (1 : Grassmann N)))‖ ≤
        ((1 + Real.exp (-(48*β*t^2))/64)^(N.val^4))⁻¹ := by
  obtain ⟨r,u,b⟩ := vacuum_cost hc
  refine ⟨r,u,fun β t p v w N => ?_⟩
  have z := (vacuum_mass N β hc).2
  have m := (hard_closed (N*2) t).measurableSet
  have q := setIntegral_nonneg (μ:=gaugeMeasure (N*2)) m (fun U _ => vacuum_nonneg β hc U)
  rw [vacuum_event β hc m,Complex.norm_of_nonneg (div_nonneg q z.le),
    div_le_iff₀ z,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  exact b β t p v w N

end
end Paper.Occupied
