import Paper.HardRoof
import Paper.Observables
import Paper.Marked

/-! # Changing the gauge weight before dividing by the integrated vacuum -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Phase YM.CF.Paige
open YM.CF.Spire YM.CF.Brace YM.CF.Drapes YM.CF.Peaks YM.CF.Scroll YM.CF.Vault
open MeasureTheory Filter
open scoped Topology
variable {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)

include hc in
/-- A single collar works on every lattice, independently of the bare coupling. -/
theorem positive_collar :
    ∃ r : ℝ, 0 < r ∧ ∀ g : SU2, ‖g.val-1‖ ≤ r → 0 < c g := by
  obtain ⟨f,h,k⟩ := hc.smooth
  have v := hc.one
  rw [k] at v
  have v' : 0 < f 2 := by simpa [trace_fin_two] using v
  have s : ∀ᶠ x in 𝓝 (2:ℝ), 0 < f x :=
    h.continuous.continuousAt.eventually (lt_mem_nhds v')
  obtain ⟨a,b,d⟩ := Metric.eventually_nhds_iff.mp s
  refine ⟨Real.sqrt (a/2),Real.sqrt_pos.mpr (half_pos b),fun g t => ?_⟩
  rw [k]
  apply d
  rw [Real.dist_eq,abs_sub_comm,← size_trace]
  exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans_lt
    ((Real.sq_sqrt (half_pos b).le).trans_lt (half_lt_self b))

theorem positive_on_mask {t : ℝ} (a : ∀ g : SU2, ‖g.val-1‖ ≤ t → 0 < c g)
    {U : GaugeField N} (s : U ∈ hardSet N t) : 0 < wilsonWeight β c U := by
  refine Finset.prod_pos fun p _ => ?_
  split_ifs with h
  · exact mul_pos (Real.exp_pos _) (a _ ((hard_condition U t).mp s _ _ _ (ne_of_lt h)))
  exact one_pos

include hc in
theorem uniform_support :
    ∃ r : ℝ, 0 < r ∧ ∀ N : ℕ+, ∀ β t : ℝ, t ≤ r →
      ∀ U ∈ hardSet N t, 0 < wilsonWeight β c U := by
  obtain ⟨r,p,f⟩ := positive_collar hc
  exact ⟨r,p,fun _ β _ h _ s => positive_on_mask β (fun g k => f g (k.trans h)) s⟩
variable {t : ℝ} (u : 0 < t) (F : GaugeField (N*2) → ℝ) (p : Continuous F)
  (s : ∀ U ∈ hardSet (N*2) t, 0 < wilsonWeight β c U)

/-- Only gauge factors are divided. Both Grassmann polynomials remain intact. -/
def relative (β : ℝ) (c : SU2 → ℝ) (t : ℝ) (F : GaugeField (N*2) → ℝ)
    (U : GaugeField (N*2)) :=
  (hardSet _ t).indicator (fun V => Real.exp (-F V) / wilsonWeight β c V) U

include s in
theorem relative_eq (U : GaugeField (N*2)) :
    wilsonWeight β c U * relative β c t F U =
      (hardSet _ t).indicator (fun V => Real.exp (-F V)) U := by
  unfold relative
  by_cases h : U ∈ hardSet _ t
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,mul_div_cancel₀ _ (s U h).ne']
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,mul_zero]

include hc p s in
theorem relative_tame {O : GaugeField (N*2) → Grassmann N} (h : Tame O) :
    Tame fun U => (relative β c t F U : ℂ) • O U := by
  have f : ContinuousOn (fun U => Real.exp (-F U) / wilsonWeight β c U) (hardSet _ t) :=
    p.neg.rexp.continuousOn.div ((wilsonFamily N β hc).continuous.continuousOn)
      (fun x a => (s x a).ne')
  have m : Measurable (relative β c t F) := by
    have v : Measurable (wilsonWeight (N:=N*2) β c) := (wilsonFamily N β hc).continuous.measurable
    exact (p.neg.rexp.measurable.div v).indicator (hard_closed _ t).measurableSet
  refine h.smul (Complex.continuous_ofReal.measurable.comp m) ?_
  obtain ⟨C,z⟩ := (hard_closed _ t).isCompact.exists_bound_of_continuousOn f
  refine ⟨max C 0,fun U => ?_⟩
  rw [Function.comp_apply,Complex.norm_real]
  unfold relative
  by_cases b : U ∈ hardSet _ t
  · rw [Set.indicator_of_mem b]
    exact (z U b).trans (le_max_left _ _)
  rw [Set.indicator_of_notMem b,norm_zero]
  exact le_max_right _ _

include s in
theorem relative_integral (O : GaugeField (N*2) → Grassmann N) :
    latticeIntegral β c (fun U => (relative β c t F U : ℂ) • O U) =
      ∫ U, (((hardSet _ t).indicator (fun V => Real.exp (-F V)) U : ℝ) : ℂ) *
        berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U)
          ∂gaugeMeasure (N*2) := by
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only [opposite]
  rw [mul_smul_comm,map_smul,smul_eq_mul,← mul_assoc,← Complex.ofReal_mul,relative_eq β F s]
  rfl

include hc s u p in
/-- Positivity of the reweighting denominator even with zero modes in the mask. -/
theorem relative_positive :
    0 < expectation β c (fun U => (relative β c t F U : ℂ) • (1 : Grassmann N)) := by
  let w := (hardSet (N*2) t).indicator (fun V => Real.exp (-F V))
  obtain ⟨a,b,q,j,v⟩ := hard_data _ (hard_closed _ t) (hard_neighborhood _ u) F p
  have g : ∀ U, w U ≠ 0 → Regular (fermionLinks U) :=
    fun U h => (wilsonFamily N β hc).regular U (s U ((v U).mp h)).ne'
  have z := masked_positive w a b g q j
  have r := (finite_functional (opposite N) (wilsonFamily N β hc)).2.2.2.1
  have d := relative_integral β F s (fun _ => 1)
  simp only [mul_one] at d
  have f : latticeIntegral β c (fun U => (relative β c t F U : ℂ) • (1 : Grassmann N)) =
      (∫ U, (w U : ℂ) * gluinoIntegral (opposite N) (fermionLinks U) 0 0
        ∂gaugeMeasure (N*2)) * massIntegral N := by
    rw [d,← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ (masked_vacuum w g))
  rw [expectation,f,partition_function β hc,mul_div_mul_right _ _ mass_ne]
  exact div_pos z r

include hc s in
theorem relative_quotient (O : GaugeField (N*2) → Grassmann N) :
    expectation β c (fun U => (relative β c t F U : ℂ) • O U) /
    expectation β c (fun U => (relative β c t F U : ℂ) • (1 : Grassmann N)) =
    (∫ U, (((hardSet _ t).indicator (fun V => Real.exp (-F V)) U : ℝ) : ℂ) *
        berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U)
          ∂gaugeMeasure (N*2)) /
    (∫ U, (((hardSet _ t).indicator (fun V => Real.exp (-F V)) U : ℝ) : ℂ) *
        berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)))
          ∂gaugeMeasure (N*2)) := by
  rw [expectation,expectation,div_div_div_cancel_right₀ (latticeIntegral_one_ne N β hc),
    relative_integral β F s O,relative_integral β F s (fun _ => 1)]
  simp only [mul_one]

include hc s u p in
/-- The normalized difference equals a centered mixed insertion divided by
the integrated relative weight. No inverse of the gluino operator occurs. -/
theorem relative_error (O : GaugeField (N*2) → Grassmann N) :
    let V := expectation β c (fun U => (relative β c t F U : ℂ) • (1 : Grassmann N))
    let X := expectation β c (fun U => (relative β c t F U : ℂ) • O U)
    ‖X / V - expectation β c O‖ =
      ‖X - expectation β c O * V‖ / ‖V‖ := by
  intro V X
  have z : V ≠ 0 := (relative_positive hc β u F p s).ne'
  rw [div_sub' z,norm_div,mul_comm V]

end
end Paper.Occupied
