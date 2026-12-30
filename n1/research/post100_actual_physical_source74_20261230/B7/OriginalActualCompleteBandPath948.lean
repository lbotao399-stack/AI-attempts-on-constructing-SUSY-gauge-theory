import OriginalActualCompleteNeumannPath948

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
open scoped BigOperators Matrix
namespace OriginalActualCompletePathMatrix948
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Literal inverse-square-root coefficients of the primary Band and
Curved source. Recurrence follows the formal binomial series. -/
noncomputable def bandCoeff : ℕ → ℂ
  | 0 => 1
  | k+1 => bandCoeff k * (-(2*(k:ℂ)+1)/(2*(k:ℂ)+2))

theorem bandCoeff_norm_le (k : ℕ) : ‖bandCoeff k‖ ≤ 1 := by
  induction k with
  | zero => simp [bandCoeff]
  | succ k ih =>
    rw [bandCoeff, norm_mul]
    have hc : ‖(-(2*(k:ℂ)+1)/(2*(k:ℂ)+2))‖ ≤ 1 := by
      rw [norm_div, norm_neg]
      have h1 : (2*(k:ℂ)+1) = ((2*(k:ℝ)+1:ℝ):ℂ) := by push_cast; ring
      have h2 : (2*(k:ℂ)+2) = ((2*(k:ℝ)+2:ℝ):ℂ) := by push_cast; ring
      rw [h1,h2,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ)+1),
        abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ)+2)]
      apply (div_le_iff₀ (by positivity)).2
      linarith
    exact mul_le_one₀ ih (norm_nonneg _) hc

/-- Arbitrary genuine coefficient sequence on actual ordered powers:
each source branch remains a distinct original occurrence. -/
noncomputable def powerSeriesPath (c : ℕ → ℂ) (E : PathMatrix n n) : ℕ → PathMatrix n n
  | 0 => scalePath (c 0) unitPath
  | k+1 => addPath (powerSeriesPath c E k) (scalePath (c (k+1)) (powPath E (k+1)))

omit [DecidableEq n] in
theorem scalePathBoth (z : ℂ) (A : PathMatrix n n) (a : ℝ) (hA : PathBoth A a) :
    PathBoth (scalePath z A) (‖z‖*a) := by
  constructor
  · intro i
    rw [absPrice_scalePath]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hA.1 i) (norm_nonneg _)
  · intro i
    rw [absPrice_transposePath, absPrice_scalePath, Matrix.transpose_smul]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have h := hA.2 i
    rw [absPrice_transposePath] at h
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

omit [DecidableEq n] in
theorem pathBoth_mono (A : PathMatrix n n) (a b : ℝ) (hA : PathBoth A a) (hab : a ≤ b) :
    PathBoth A b := ⟨fun i => le_trans (hA.1 i) hab, fun i => le_trans (hA.2 i) hab⟩

theorem powerSeriesPathBoth (c : ℕ → ℂ) (E : PathMatrix n n) (q : ℝ)
    (hq : 0 ≤ q) (hE : PathBoth E q) (hc : ∀ k, ‖c k‖ ≤ 1) (k : ℕ) :
    PathBoth (powerSeriesPath c E k) (∑ j ∈ Finset.range (k+1), q^j) := by
  induction k with
  | zero =>
    simp only [powerSeriesPath, Finset.sum_range_one, pow_zero]
    apply pathBoth_mono _ (‖c 0‖*1) _
      (scalePathBoth _ _ _ unitPathBoth)
    simpa using hc 0
  | succ k ih =>
    rw [powerSeriesPath, Finset.sum_range_succ]
    have hp := powPathBoth E q hq hE (k+1)
    have hs := scalePathBoth (c (k+1)) _ _ hp
    have hm : ‖c (k+1)‖ * q^(k+1) ≤ q^(k+1) := by
      simpa using mul_le_mul_of_nonneg_right (hc (k+1)) (pow_nonneg hq _)
    exact pathBoth_add _ _ _ _ ih (pathBoth_mono _ _ _ hs hm)

theorem geom_finite_le (q : ℝ) (hq : 0 ≤ q) (hl : q < 1) (k : ℕ) :
    (∑ j ∈ Finset.range k, q^j) ≤ 1/(1-q) := by
  have h : 0 < 1-q := by linarith
  have hp := geom_sum_mul q k
  apply (le_div_iff₀ h).2
  nlinarith [pow_nonneg hq k]

/-- Actual grouped defect band series on a fixed complete source with
q<1. No replacement of true signed W²−1 by an ungrouped price. -/
theorem bandPathBoth (E : PathMatrix n n) (q : ℝ) (hq : 0 ≤ q) (hl : q < 1)
    (hE : PathBoth E q) (k : ℕ) :
    PathBoth (powerSeriesPath bandCoeff E k) (1/(1-q)) :=
  pathBoth_mono _ _ _ (powerSeriesPathBoth bandCoeff E q hq hE bandCoeff_norm_le k)
    (geom_finite_le q hq hl (k+1))

theorem powerSeriesPathSigned (c : ℕ → ℂ) (E : PathMatrix n n) (k : ℕ) :
    signed (powerSeriesPath c E k) =
      ∑ j ∈ Finset.range (k+1), c j • (signed E)^j := by
  induction k with
  | zero => simp [powerSeriesPath, signed_scalePath, unitPath_signed]
  | succ k ih =>
    rw [powerSeriesPath, signed_addPath, signed_scalePath, powPath_signed, ih]
    exact (Finset.sum_range_succ (fun j => c j • (signed E)^j) (k+1)).symm

end OriginalActualCompletePathMatrix948
#print axioms OriginalActualCompletePathMatrix948.bandCoeff_norm_le
#print axioms OriginalActualCompletePathMatrix948.powerSeriesPathBoth
#print axioms OriginalActualCompletePathMatrix948.bandPathBoth
#print axioms OriginalActualCompletePathMatrix948.powerSeriesPathSigned
