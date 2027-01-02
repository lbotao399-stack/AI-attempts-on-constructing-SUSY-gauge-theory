import PairedPhysical
import ChiralWilson

/-! # Separated physical moments under their own massless Wilson law -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff Reflection
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} {j : ℕ} {d : ℝ}
    (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    (hd : 0 < d) (x : Fin j → Lattice N) (hx : Function.Injective x)
    (l : Fin j → Field) (Z : Matrix Field Field ℂ)
include h

theorem chiralMass_integrable (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (v : List ((Lattice N × Bool) × Fin 3)) :
    Integrable (fun U => chiralMass cut (fermionLinks U) s v) μ :=
  ((sigma_fiber_integrable cut h
    (gaussianOn (chiralSource s) * ((v.map colourPair).prod * 1))).div_const (sigmaConstant N)).re

omit [IsFiniteMeasure μ] in
theorem chiralMass_massPartition (hm : d^2 < 1) :
    (∫ U, chiralMass cut (fermionLinks U) (fun _ => d^2) [] ∂μ) = massPartition cut μ (d^2) := by
  rw [massPartition]
  refine integral_congr_ae ?_
  filter_upwards [h] with U hu
  rw [chiralMass_uniform cut _ hu _ hm,massPoly_eval]
  have hg : 0 ≤ gluinoIntegral cut (fermionLinks U) (d^2) 0 := by
    rcases (sq_nonneg d).eq_or_lt with e|e
    · rw [← e]
      exact gluino_nonneg cut _ hu
    · exact (gluino_pos cut _ hu e hm.le).le
  exact congrArg Complex.re (Complex.eq_coe_norm_of_nonneg hg)

include hd hx

theorem paired_moment_source (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (hs : ∀ p, p.1.1 ∈ List.ofFn x → s p = d) :
    (∫ U, ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ∂μ) ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) *
        (Real.sqrt j.factorial * ∫ U, chiralMass cut (fermionLinks U) (fun p => s p^2) [] ∂μ) := by
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (amplitude_integrable cut h (column_tame x l Z)).norm
    (((chiralMass_integrable cut h _ _).const_mul _).const_mul _) ?_
  filter_upwards [h] with U hu
  exact paired_column_source cut _ hu U hd x hx l Z s hs

theorem paired_moment_source_parity (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (hs : ∀ p, p.1.1 ∈ List.ofFn x → s p = d)
    (hZ : ∀ a b, ¬ (a.fermionic ↔ b.fermionic) → Z a b = 0) :
    (∫ U, ‖amplitude cut (fermionLinks U) (column x l Z U)‖ ∂μ) ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) *
        (Real.sqrt (∑ i, pairedDegree (l i)).factorial *
          ∫ U, chiralMass cut (fermionLinks U) (fun p => s p^2) [] ∂μ) := by
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (amplitude_integrable cut h (column_tame x l Z)).norm
    (((chiralMass_integrable cut h _ _).const_mul _).const_mul _) ?_
  filter_upwards [h] with U hu
  exact paired_column_source_parity cut _ hu U hd x hx l Z s hs hZ

omit hd hx h [IsFiniteMeasure μ] in
private theorem weight_ratio (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    {O : GaugeField (N*2) → Grassmann N} {A B : ℝ}
    (hb : (∫ U, ‖amplitude (opposite N) (fermionLinks U) (O U)‖ ∂weightLaw (wilsonFamily N β hw)) ≤
      A * B) :
    ‖expectation β w O‖ ≤ A *
      (B / massPartition (opposite N) (weightLaw (wilsonFamily N β hw)) 0) := by
  have hz := weightLaw_vacuum (wilsonFamily N β hw) (opposite N)
  rw [weightLaw_expectation β hw,norm_div,Complex.norm_real,Real.norm_of_nonneg hz.le,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans hb) hz.le

omit h [IsFiniteMeasure μ] in
theorem paired_column_wilson (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) (hm : d^2 < 1) :
    let ν := weightLaw (wilsonFamily N β hw)
    ‖expectation β w (column x l Z)‖ ≤
      ((∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) * Real.sqrt j.factorial) *
        (massPartition (opposite N) ν (d^2) / massPartition (opposite N) ν 0) := by
  intro ν
  have hr := weightLaw_regular (wilsonFamily N β hw)
  refine weight_ratio β hw ?_
  rw [mul_assoc,← chiralMass_massPartition _ hr hm]
  exact paired_moment_source _ hr hd x hx l Z (fun _ => d) (fun _ _ => rfl)

omit h [IsFiniteMeasure μ] in
theorem paired_column_wilson_parity (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) (hm : d^2 < 1)
    (hZ : ∀ a b, ¬ (a.fermionic ↔ b.fermionic) → Z a b = 0) :
    let ν := weightLaw (wilsonFamily N β hw)
    ‖expectation β w (column x l Z)‖ ≤
      ((∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) * Real.sqrt (∑ i, pairedDegree (l i)).factorial) *
        (massPartition (opposite N) ν (d^2) / massPartition (opposite N) ν 0) := by
  intro ν
  have hr := weightLaw_regular (wilsonFamily N β hw)
  refine weight_ratio β hw ?_
  rw [mul_assoc,← chiralMass_massPartition _ hr hm]
  exact paired_moment_source_parity _ hr hd x hx l Z (fun _ => d) (fun _ _ => rfl) hZ

omit h [IsFiniteMeasure μ] in
theorem paired_column_wilson_local (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (hZ : ∀ a b, ¬ (a.fermionic ↔ b.fermionic) → Z a b = 0) :
    let ν := weightLaw (wilsonFamily N β hw)
    ‖expectation β w (column x l Z)‖ ≤
      ((∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) * Real.sqrt (∑ i, pairedDegree (l i)).factorial) *
        ((∫ U, chiralMass (opposite N) (fermionLinks U)
          (fun p => if p.1.1 ∈ List.ofFn x then d^2 else 0) [] ∂ν) /
          massPartition (opposite N) ν 0) := by
  intro ν
  have hr := weightLaw_regular (wilsonFamily N β hw)
  refine weight_ratio β hw ?_
  rw [mul_assoc]
  simpa only [ite_pow,zero_pow (by decide : 2 ≠ 0)] using
    paired_moment_source_parity (opposite N) hr hd x hx l Z
      (fun p => if p.1.1 ∈ List.ofFn x then d else 0) (fun p hp => if_pos hp) hZ

end
end Paper.Occupied
