import GoldSubsequence

/-! # A subsequence criterion for separated mixed columns at fixed period

Depth, microscopic action, field labels, matrix and sites may all vary.
Only the final coupling and the physical diagonal budget are bounded.
All constraints need hold only eventually. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section

theorem retained_value_eventually {a : Side} {D M : ℝ} (y : ℕ → ℂ)
    (h : ∀ᶠ n in atTop, ∃ Z ∈ retainedVacua a D, (∫ s, Z (readLinks s) ∂city _) = 1 ∧
      ∃ F ∈ retainedTests a D M, (∫ s, Z (readLinks s) * F (readLinks s) ∂city _) = y n) :
    ∃ Z ∈ retainedVacua a D, (∫ s, Z (readLinks s) ∂city _) = 1 ∧
      ∃ F ∈ retainedTests a D M, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (y ∘ φ) atTop (𝓝 (∫ s, Z (readLinks s) * F (readLinks s) ∂city _)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  obtain ⟨Z,hZ,ht,F,hF,φ,hφ,he⟩ := retained_value_subsequence (fun n => y (k+n))
    (fun n => hk _ (Nat.le_add_right k n))
  exact ⟨Z,hZ,ht,F,hF,fun n => k+φ n,fun _ _ h => Nat.add_lt_add_left (hφ h) _,he⟩

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (i : ℕ)
    (β : ℕ → ℕ → ℝ) (d j : ℕ → ℕ) (b : ℕ → ℝ) (w : ℕ → SU2 → ℝ)
    {D M : ℝ} (hM : 0 ≤ M)
include G hM

theorem gold_column_subsequence
    (x : ∀ n, Fin (j n) → Lattice (cell m B R.L (i+(d n+1))))
    (l : ∀ n, Fin (j n) → Field) (Z : ℕ → Matrix Field Field ℂ) (a : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, ChiralEntry (cell m B R.L (i+(d n+1))) (b n) (w n) ∧
      |β n (i+1)*K.bind.penalty| ≤ D ∧ Function.Injective (x n) ∧ 0 < a n ∧
      ((∏ t, ∑ p, ‖Z n (l n t) p‖ * pairedFactor (a n) p) * Real.sqrt (j n).factorial) *
        diagonalSum (x n) (a n) (expectation (b n) (w n)) ≤ M) :
    let y := fun n => expectation (b n) (w n) (column (x n) (l n) (Z n))
    ∃ H ∈ retainedVacua (cell m B R.L i) D, (∫ s, H (readLinks s) ∂city _) = 1 ∧
      ∃ F ∈ retainedTests (cell m B R.L i) D M, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (y ∘ φ) atTop (𝓝 (∫ s, H (readLinks s) * F (readLinks s) ∂city _)) := by
  intro y
  refine retained_value_eventually y ?_
  filter_upwards [h] with n hn
  obtain ⟨hc,hD,hx,ha,hm⟩ := hn
  have ho := column_tame (x n) (l n) (Z n)
  have hb := sourceBeam_diagonal_norm hc (x n) (a n) ho (by
    intro V hV
    rw [mul_assoc]
    exact local_column_bound _ _ hV V ha _ hx _ _ (diagonalSum_nonneg (x n) (a n) _)
      (diagonalSum_bound (x n) (a n) _ _ V)) hm
  exact retainedBeam_represents G m B (β n) i (d n) hD hM hc ho hb

end
end Paper.Occupied
