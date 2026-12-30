import OriginalActualCountableBandPath948

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace OriginalActualCompletePathMatrix948
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev SeriesColumn (E : PathMatrix n n) (j : n) :=
  Σ k : ℕ, Σ i : n, (powPath E k).Path i j

def colSeriesPrice (c : ℕ→ℂ) (E : PathMatrix n n) (j : n) (p : SeriesColumn E j) : ℝ :=
  entrySeriesPrice c E p.2.1 j ⟨p.1,p.2.2⟩

theorem colPrice_factor (c : ℕ→ℂ) (E : PathMatrix n n) (j : n) (k : ℕ) :
    (∑' p : Σ i : n, (powPath E k).Path i j, colSeriesPrice c E j ⟨k,p⟩) =
      ‖c k‖*(∑ i, absPrice (powPath E k) i j) := by
  letI : ∀ i,Fintype ((powPath E k).Path i j) := fun i => (powPath E k).finite i j
  rw [tsum_fintype,Fintype.sum_sigma]
  simp only [colSeriesPrice,entrySeriesPrice,entryCoef,absPrice,norm_mul,Finset.mul_sum,mul_assoc]

theorem colPrice_power_le (c : ℕ→ℂ) (E : PathMatrix n n) (q : ℝ)
    (hq : 0 ≤ q) (hE : PathBoth E q) (hc : ∀ k,‖c k‖≤1) (j : n) (k : ℕ) :
    (∑' p : Σ i : n, (powPath E k).Path i j, colSeriesPrice c E j ⟨k,p⟩)≤q^k := by
  rw [colPrice_factor]
  have h := (powPathBoth E q hq hE k).2 j
  rw [absPrice_transposePath] at h
  simp only [Matrix.transpose_apply] at h
  calc
    _ ≤ ‖c k‖*q^k := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ q^k := by simpa using mul_le_mul_of_nonneg_right (hc k) (pow_nonneg hq _)

theorem colSeriesPrice_nonneg (c : ℕ→ℂ) (E : PathMatrix n n) (j : n) (p : SeriesColumn E j) :
    0≤colSeriesPrice c E j p :=
  mul_nonneg (norm_nonneg _) ((powPath E p.1).weight_nonneg _ _ _)

theorem colSeriesPrice_summable (c : ℕ→ℂ) (E : PathMatrix n n) (q : ℝ)
    (hq : 0 ≤ q) (hl : q<1) (hE : PathBoth E q) (hc : ∀ k,‖c k‖≤1) (j : n) :
    Summable (colSeriesPrice c E j) := by
  apply (summable_sigma_of_nonneg (colSeriesPrice_nonneg c E j)).mpr
  constructor
  · intro k
    letI : ∀ i,Fintype ((powPath E k).Path i j) := fun i => (powPath E k).finite i j
    exact (hasSum_fintype _).summable
  · apply Summable.of_norm_bounded (fun k => q^k) (summable_geometric_of_lt_one hq hl)
    intro k
    rw [Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg (fun p => colSeriesPrice_nonneg c E j ⟨k,p⟩))]
    exact colPrice_power_le c E q hq hE hc j k

theorem colSeriesPrice_bound (c : ℕ→ℂ) (E : PathMatrix n n) (q : ℝ)
    (hq : 0 ≤ q) (hl : q<1) (hE : PathBoth E q) (hc : ∀ k,‖c k‖≤1) (j : n) :
    ∑' p : SeriesColumn E j,colSeriesPrice c E j p ≤ 1/(1-q) := by
  have hs := colSeriesPrice_summable c E q hq hl hE hc j
  rw [hs.tsum_sigma,one_div,← tsum_geometric_of_lt_one hq hl]
  exact Summable.tsum_le_tsum (colPrice_power_le c E q hq hE hc j)
    hs.sigma (summable_geometric_of_lt_one hq hl)

end
end OriginalActualCompletePathMatrix948
#print axioms OriginalActualCompletePathMatrix948.colSeriesPrice_summable
#print axioms OriginalActualCompletePathMatrix948.colSeriesPrice_bound
