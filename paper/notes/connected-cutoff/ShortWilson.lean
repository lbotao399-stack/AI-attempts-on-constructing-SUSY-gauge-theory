import MinorShort
import ThermalReading
import LatticeBox

/-! # Short prefixes for the mixed readings of Paper.Target

At fixed test, no power of the side length or inverse spacing is lost in
passing to the sampled correlation.  The only vacuum denominator used
is that of the original Wilson law.
-/
namespace Paper.Occupied
open Reflection ConnectedCutoff
open scoped SchwartzMap
noncomputable section
variable {N : ℕ+} {k : ℕ} {w : SU2 → ℝ}

private theorem expectation_of_baseMoment (β : ℝ) (hw : IsCutoff w)
    (O : GaugeField (N*2) → Grassmann N) {C : ℝ}
    (h : let μ := weightLaw (wilsonFamily N β hw)
         ‖baseMoment (opposite N) μ O / baseMoment (opposite N) μ (fun _ => 1)‖ ≤ C) :
    ‖expectation β w O‖ ≤ C := by
  dsimp only at h
  rw [base_vacuum _ (weightLaw_regular _)] at h
  rw [weightLaw_expectation β hw]
  exact h

private theorem latticeCorrelation_of_expectation (f : 𝓢(Fin k → Space,ℂ))
    (hf : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ+) (a β : ℝ) (w : SU2 → ℝ) (_ : 0 < a) (_ : a ≤ 1)
      (l : Fin k → Field) (Z : Matrix Field Field ℂ) (C : ℝ),
      (∀ x : Fin k → Lattice N, ‖expectation β w (column x l Z)‖ ≤ C) →
      ‖latticeCorrelation (N:=N) a β w Z l f‖ ≤ B * C := by
  obtain ⟨B,hB,hf'⟩ := lattice_sum_compact f f.continuous hf
  refine ⟨B,hB,?_⟩
  intro N a β w ha ha1 l Z C h
  have hC := (norm_nonneg _).trans (h (fun _ => 0))
  unfold latticeCorrelation
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hf' N a ha ha1) hC))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

theorem expectation_mass_geometric (β : ℝ) (hw : IsCutoff w) (x : Fin k → Lattice N)
    (l : Fin k → Field) (Z : Matrix Field Field ℂ) (d : Fin k → ℕ)
    (hd : ∀ i m, Z (l i) m ≠ 0 → minorDegree m ≤ d i)
    {r : ℕ} (hr : (∑ i, d i) / 2 ≤ r) :
    let μ := weightLaw (wilsonFamily N β hw)
    ‖expectation β w (column x l Z)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
        (Real.sqrt ((∑ j ∈ Finset.range (r+1), massCoeff (opposite N) μ j) *
                    (∑ j ∈ Finset.range (r+2), massCoeff (opposite N) μ j)) /
          massCoeff (opposite N) μ 0) :=
  expectation_of_baseMoment β hw _
    (baseMoment_mass_geometric (opposite N) (weightLaw_regular _) x l Z d hd hr)

theorem latticeCorrelation_mass_geometric (f : 𝓢(Fin k → Space,ℂ)) (hf : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ+) (a β : ℝ) (hw : IsCutoff w) (_ : 0 < a) (_ : a ≤ 1)
      (l : Fin k → Field) (Z : Matrix Field Field ℂ) (d : Fin k → ℕ),
      (∀ i m, Z (l i) m ≠ 0 → minorDegree m ≤ d i) →
      ∀ {r : ℕ}, (∑ i, d i) / 2 ≤ r →
      let μ := weightLaw (wilsonFamily N β hw)
      ‖latticeCorrelation (N:=N) a β w Z l f‖ ≤
        B * ((∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
          (Real.sqrt ((∑ j ∈ Finset.range (r+1), massCoeff (opposite N) μ j) *
                    (∑ j ∈ Finset.range (r+2), massCoeff (opposite N) μ j)) /
            massCoeff (opposite N) μ 0)) := by
  obtain ⟨B,hB,h⟩ := latticeCorrelation_of_expectation f hf
  exact ⟨B,hB,fun N a β hw ha ha1 l Z d hd _ hr =>
    h N a β w ha ha1 l Z _ (fun x => expectation_mass_geometric β hw x l Z d hd hr)⟩

theorem latticeCorrelation_mass_geometric_parity (f : 𝓢(Fin k → Space,ℂ)) (hf : TimeOrdered f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ+) (a β : ℝ) (hw : IsCutoff w) (_ : 0 < a) (_ : a ≤ 1)
      (l : Fin k → Field) (Z : Matrix Field Field ℂ),
      (∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0) →
      let μ := weightLaw (wilsonFamily N β hw)
      ‖latticeCorrelation (N:=N) a β w Z l f‖ ≤
        B * ((∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
          (Real.sqrt ((∑ j ∈ Finset.range ((∑ i, minorDegree (l i))/2+1), massCoeff (opposite N) μ j) *
                      (∑ j ∈ Finset.range ((∑ i, minorDegree (l i))/2+2), massCoeff (opposite N) μ j)) /
            massCoeff (opposite N) μ 0)) := by
  obtain ⟨B,hB,h⟩ := latticeCorrelation_mass_geometric (w:=w) f hf.1
  exact ⟨B,hB,fun N a β hw ha ha1 l Z hZ =>
    h N a β hw ha ha1 l Z (fun i => minorDegree (l i)) (minorDegree_parity l Z hZ) le_rfl⟩

theorem expectation_mass_short (β : ℝ) (hw : IsCutoff w) (x : Fin k → Lattice N)
    (l : Fin k → Field) (Z : Matrix Field Field ℂ) (d : Fin k → ℕ)
    (hd : ∀ i m, Z (l i) m ≠ 0 → minorDegree m ≤ d i)
    {r : ℕ} (hr : (∑ i, d i) / 2 + 1 ≤ r) :
    let μ := weightLaw (wilsonFamily N β hw)
    ‖expectation β w (column x l Z)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
        ((∑ j ∈ Finset.range (r+1), massCoeff (opposite N) μ j) /
          massCoeff (opposite N) μ 0) :=
  expectation_of_baseMoment β hw _
    (baseMoment_mass_short (opposite N) (weightLaw_regular _) x l Z d hd hr)

theorem latticeCorrelation_mass_short (f : 𝓢(Fin k → Space,ℂ)) (hf : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ+) (a β : ℝ) (hw : IsCutoff w) (_ : 0 < a) (_ : a ≤ 1)
      (l : Fin k → Field) (Z : Matrix Field Field ℂ) (d : Fin k → ℕ),
      (∀ i m, Z (l i) m ≠ 0 → minorDegree m ≤ d i) →
      ∀ {r : ℕ}, (∑ i, d i) / 2 + 1 ≤ r →
      let μ := weightLaw (wilsonFamily N β hw)
      ‖latticeCorrelation (N:=N) a β w Z l f‖ ≤
        B * ((∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
          ((∑ j ∈ Finset.range (r+1), massCoeff (opposite N) μ j) /
            massCoeff (opposite N) μ 0)) := by
  obtain ⟨B,hB,h⟩ := latticeCorrelation_of_expectation f hf
  exact ⟨B,hB,fun N a β hw ha ha1 l Z d hd _ hr =>
    h N a β w ha ha1 l Z _ (fun x => expectation_mass_short β hw x l Z d hd hr)⟩

theorem latticeCorrelation_mass_short_parity (f : 𝓢(Fin k → Space,ℂ)) (hf : TimeOrdered f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ+) (a β : ℝ) (hw : IsCutoff w) (_ : 0 < a) (_ : a ≤ 1)
      (l : Fin k → Field) (Z : Matrix Field Field ℂ),
      (∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0) →
      let μ := weightLaw (wilsonFamily N β hw)
      ‖latticeCorrelation (N:=N) a β w Z l f‖ ≤
        B * ((∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor 1 m) *
          ((∑ j ∈ Finset.range ((∑ i, minorDegree (l i))/2+2), massCoeff (opposite N) μ j) /
            massCoeff (opposite N) μ 0)) := by
  obtain ⟨B,hB,h⟩ := latticeCorrelation_mass_short (w:=w) f hf.1
  exact ⟨B,hB,fun N a β hw ha ha1 l Z hZ =>
    h N a β hw ha ha1 l Z (fun i => minorDegree (l i)) (minorDegree_parity l Z hZ) le_rfl⟩

end
end Paper.Occupied
