import SpectralWindows.Window

/-! Single out one low equation position. Keep a strictly positive lower threshold for each high row and a finite upper threshold for each other low row. -/
namespace XuGap.SpectralWindows
noncomputable section
open scoped BigOperators

section
open Filter Topology MeasureTheory ActualFiniteSU2OverlapU01
open OrderedBound (length)
variable {k : ℕ} (s : Finset (Fin k)) (t : Fin k → ℝ) (ht : ∀ i, 0 < t i)
    (B : Fin k → ℝ) (hB : ∀ i, 0 ≤ B i)
    (j : Fin k) (hj : j ∉ s)
    (u : Fin k → ℝ) (hu : ∀ i, 0 < u i)
    (above : ∀ i ∈ s, u i ≤ t i)
    (below : ∀ i ∉ s, t i ≤ u i)
local notation "C" => ∏ i ∈ Finset.univ.erase j, price s u B i

include hB in
theorem positive (i : Fin k) : 0 ≤ price s t B i := by
  rw [price]
  apply mul_nonneg _ (hB i)
  split <;> positivity

include hB hu above below

theorem compare (i : Fin k) : price s t B i ≤ price s u B i := by
  rw [price,price]
  refine mul_le_mul_of_nonneg_right ?_ (hB i)
  by_cases h : i ∈ s
  · rw [if_pos h,if_pos h]
    exact inv_anti₀ (Real.sqrt_pos.mpr (hu i)) (Real.sqrt_le_sqrt (above i h))
  rw [if_neg h,if_neg h]
  exact Real.sqrt_le_sqrt (below i h)

include hj in
theorem decay : (∏ i, price s t B i) ≤ Real.sqrt (t j) * (B j * C) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    show price s t B j = Real.sqrt (t j) * B j by rw [price,if_neg hj],← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun i _ => positive s t B hB i)
      (fun i _ => compare s t B hB u hu above below i))
    (mul_nonneg (Real.sqrt_nonneg _) (hB j))

end

/-! A uniform vanishing estimate for the actual cutoff functional and its spectral total variation. The period, cutoff and finite Borel partition may all vary together. -/
section
open Filter Topology MeasureTheory ActualFiniteSU2OverlapU01
open OrderedBound (length)
variable {k : ℕ} (s : Finset (Fin k)) (t : ℕ → Fin k → ℝ)
    (ht : ∀ l i, 0 < t l i)
    (B : Fin k → ℝ) (hB : ∀ i, 0 ≤ B i)
    (j : Fin k) (hj : j ∉ s)
    (u : Fin k → ℝ) (hu : ∀ i, 0 < u i)
    (above : ∀ l i, i ∈ s → u i ≤ t l i)
    (below : ∀ l i, i ∉ s → t l i ≤ u i)
    (low : Tendsto (fun l => t l j) atTop (𝓝 0))
local notation "C" => ∏ i ∈ Finset.univ.erase j, price s u B i
variable (q : ActualU1FiniteStages)
    (F : ∀ l, (q l).gaugeConfig → Fin k → (q l).slots → ℂ)
    (b : ∀ l i z, Measurable (fun A => F l A i z))
    (p : ∀ l A, gaugeDensity (q l).beta A ≠ 0 → ∀ i,
      (q l).spacing^2 * length (F l A i) ≤ B i)
local notation "W" => fun l => rows (FixedRegulator.spacing (q l)) s (t l) (F l)

include hB hj hu above below low

theorem shrink :
    Tendsto (fun l => ∏ i, price s (t l) B i) atTop (𝓝 0) := by
  have h : Tendsto (fun l => Real.sqrt (t l j) * (B j * C)) atTop (𝓝 0) := by
    simpa using low.sqrt.mul_const (B j * C)
  exact squeeze_zero (fun l => Finset.prod_nonneg (fun i _ => positive s (t l) B hB i))
    (fun l => decay s (t l) B hB j hj u hu (above l) (below l)) h

include ht b p

theorem cutoff :
    Tendsto (fun l => actualU1CutoffSource q l ⟨k,W l⟩) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun l => ?_) (shrink s t B hB j hj u hu above below low)
  exact physical (q l).beta (q l).geometry.lower (q l).geometry.even _
    (q l).spacing_pos s _ (ht l) _ (b l) B (p l) (q l).beta_nonneg

variable {ι : ℕ → Type} [∀ l, DecidableEq (ι l)] [∀ l, Fintype (ι l)]
    (κ : ∀ l, ℝ → ι l) (hκ : ∀ l c, MeasurableSet {x | κ l x = c})
local notation "V" => fun (l : ℕ) (A : FixedRegulator.gaugeConfig (q l)) =>
  CellMeasure.variation (FixedRegulator.beta (q l)) A (κ l) (W l)
local notation "law" => fun l => linkMeasure (Geometry.n (FixedRegulator.geometry (q l)))

include hκ in
theorem cells : Tendsto (fun l => (∫ A, V l A ∂(law l)) / (actualU1VacuumDenominator (q l)).re)
    atTop (𝓝 0) := by
  have h := (shrink s t B hB j hj u hu above below low).const_mul (PairedCells.count k)
  rw [mul_zero] at h
  refine squeeze_zero (fun l => ?_) (fun l => ?_) h
  · exact div_nonneg (integral_nonneg (fun A => CellMeasure.nonnegative _ A _ _))
      (BareBound.zero_mass (q l).beta (q l).geometry.lower (q l).geometry.even).le
  exact variation (q l).beta (q l).geometry.lower (q l).geometry.even _
    (q l).spacing_pos s _ (ht l) _ (b l) B (p l) (κ l) (hκ l)

end

end
end XuGap.SpectralWindows
#print axioms XuGap.SpectralWindows.positive
#print axioms XuGap.SpectralWindows.compare
#print axioms XuGap.SpectralWindows.decay
#print axioms XuGap.SpectralWindows.shrink
#print axioms XuGap.SpectralWindows.cutoff
#print axioms XuGap.SpectralWindows.cells
