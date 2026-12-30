import OriginalActualCompleteBandPath948
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace OriginalActualCompletePathMatrix948
noncomputable section
variable {n : Type}

/-- Genuine original positive exponential/weight-penalty price is at
least one at each actual path. This is not required for finite path
algebra, but is essential for absolute signed convergence. -/
def WeightsGEOne {m : Type} (A : PathMatrix m n) : Prop :=
  ∀ i j p, 1≤A.weight i j p

theorem powWeights [Fintype n] [DecidableEq n] (E : PathMatrix n n)
    (hE : WeightsGEOne E) (k : ℕ) : WeightsGEOne (powPath E k) := by
  induction k with
  | zero => intro i j p; exact le_rfl
  | succ k ih =>
    intro i j p
    exact one_le_mul_of_one_le_of_one_le (hE _ _ _) (ih _ _ _)

theorem entryPrice_nonneg_bound [Fintype n] (A : PathMatrix n n) (r : ℝ)
    (hA : PathRow A r) (i j : n) : absPrice A i j≤r :=
  (Finset.single_le_sum (f:=fun k => absPrice A i k)
    (fun k _ => absPrice_nonneg A i k) (Finset.mem_univ j)).trans (hA i)

variable [Fintype n] [DecidableEq n]

abbrev SeriesEntry (E : PathMatrix n n) (i j : n) :=
  Σ k : ℕ, (powPath E k).Path i j

abbrev SeriesRow (E : PathMatrix n n) (i : n) :=
  Σ k : ℕ, Σ j : n, (powPath E k).Path i j

def entryCoef (c : ℕ→ℂ) (E : PathMatrix n n) (i j : n) (p : SeriesEntry E i j) : ℂ :=
  c p.1*(powPath E p.1).coef i j p.2

def entrySeriesPrice (c : ℕ→ℂ) (E : PathMatrix n n) (i j : n) (p : SeriesEntry E i j) : ℝ :=
  ‖entryCoef c E i j p‖*(powPath E p.1).weight i j p.2

def rowSeriesPrice (c : ℕ→ℂ) (E : PathMatrix n n) (i : n) (p : SeriesRow E i) : ℝ :=
  entrySeriesPrice c E i p.2.1 ⟨p.1,p.2.2⟩

theorem entryPrice_factor (c : ℕ→ℂ) (E : PathMatrix n n) (i j : n) (k : ℕ) :
    (∑' p : (powPath E k).Path i j, entrySeriesPrice c E i j ⟨k,p⟩) =
      ‖c k‖*absPrice (powPath E k) i j := by
  letI := (powPath E k).finite i j
  rw [tsum_fintype]
  simp only [entrySeriesPrice,entryCoef,absPrice,norm_mul,Finset.mul_sum,mul_assoc]

theorem rowPrice_factor (c : ℕ→ℂ) (E : PathMatrix n n) (i : n) (k : ℕ) :
    (∑' p : Σ j : n, (powPath E k).Path i j, rowSeriesPrice c E i ⟨k,p⟩) =
      ‖c k‖*(∑ j, absPrice (powPath E k) i j) := by
  letI : ∀ j, Fintype ((powPath E k).Path i j) := fun j => (powPath E k).finite i j
  rw [tsum_fintype,Fintype.sum_sigma]
  simp only [rowSeriesPrice,entrySeriesPrice,entryCoef,absPrice,norm_mul,Finset.mul_sum,mul_assoc]

theorem rowPrice_power_le (c : ℕ→ℂ) (E : PathMatrix n n) (q : ℝ)
    (hq : 0 ≤ q) (hE : PathBoth E q) (hc : ∀ k,‖c k‖≤1) (i : n) (k : ℕ) :
    (∑' p : Σ j : n, (powPath E k).Path i j, rowSeriesPrice c E i ⟨k,p⟩)≤q^k := by
  rw [rowPrice_factor]
  have h := (powPathBoth E q hq hE k).1 i
  calc
    _ ≤ ‖c k‖*q^k := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ q^k := by simpa using mul_le_mul_of_nonneg_right (hc k) (pow_nonneg hq _)

theorem rowSeriesPrice_nonneg (c : ℕ→ℂ) (E : PathMatrix n n) (i : n) (p : SeriesRow E i) :
    0≤rowSeriesPrice c E i p :=
  mul_nonneg (norm_nonneg _) ((powPath E p.1).weight_nonneg _ _ _)

theorem rowSeriesPrice_summable (c : ℕ→ℂ) (E : PathMatrix n n) (q : ℝ)
    (hq : 0 ≤ q) (hl : q<1) (hE : PathBoth E q) (hc : ∀ k,‖c k‖≤1) (i : n) :
    Summable (rowSeriesPrice c E i) := by
  apply (summable_sigma_of_nonneg (rowSeriesPrice_nonneg c E i)).mpr
  constructor
  · intro k
    letI : ∀ j,Fintype ((powPath E k).Path i j) := fun j => (powPath E k).finite i j
    exact (hasSum_fintype _).summable
  · apply Summable.of_norm_bounded (fun k => q^k) (summable_geometric_of_lt_one hq hl)
    intro k
    rw [Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg (fun p => rowSeriesPrice_nonneg c E i ⟨k,p⟩))]
    exact rowPrice_power_le c E q hq hE hc i k

/-- The complete COUNTABLE actual row (all powers, every actual
endpoint and every dependent constituent path) has a single uniform
geometric bound. No finite cutoff of the inverse series is hidden. -/
theorem rowSeriesPrice_bound (c : ℕ→ℂ) (E : PathMatrix n n) (q : ℝ)
    (hq : 0 ≤ q) (hl : q<1) (hE : PathBoth E q) (hc : ∀ k,‖c k‖≤1) (i : n) :
    ∑' p : SeriesRow E i, rowSeriesPrice c E i p ≤ 1/(1-q) := by
  have hs := rowSeriesPrice_summable c E q hq hl hE hc i
  rw [hs.tsum_sigma, one_div, ← tsum_geometric_of_lt_one hq hl]
  exact Summable.tsum_le_tsum (rowPrice_power_le c E q hq hE hc i)
    hs.sigma (summable_geometric_of_lt_one hq hl)

theorem entrySeriesPrice_summable (c : ℕ→ℂ) (E : PathMatrix n n) (q : ℝ)
    (hq : 0 ≤ q) (hl : q<1) (hE : PathBoth E q) (hc : ∀ k,‖c k‖≤1) (i j : n) :
    Summable (entrySeriesPrice c E i j) := by
  apply (summable_sigma_of_nonneg (fun p => mul_nonneg (norm_nonneg _)
    ((powPath E p.1).weight_nonneg _ _ _))).mpr
  constructor
  · intro k
    letI := (powPath E k).finite i j
    exact (hasSum_fintype _).summable
  · apply Summable.of_norm_bounded (fun k => q^k) (summable_geometric_of_lt_one hq hl)
    intro k
    change ‖∑' p : (powPath E k).Path i j, entrySeriesPrice c E i j ⟨k,p⟩‖≤q^k
    rw [entryPrice_factor,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (norm_nonneg _) (absPrice_nonneg _ _ _))]
    have h := entryPrice_nonneg_bound (powPath E k) (q^k) (powPathBoth E q hq hE k).1 i j
    calc
      _ ≤ ‖c k‖*q^k := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ ≤ q^k := by simpa using mul_le_mul_of_nonneg_right (hc k) (pow_nonneg hq _)

theorem entryCoef_summable (c : ℕ→ℂ) (E : PathMatrix n n) (q : ℝ)
    (hq : 0 ≤ q) (hl : q<1) (hE : PathBoth E q) (hc : ∀ k,‖c k‖≤1)
    (hw : WeightsGEOne E) (i j : n) :
    Summable (entryCoef c E i j) := by
  apply Summable.of_norm_bounded _ (entrySeriesPrice_summable c E q hq hl hE hc i j)
  intro p
  exact le_mul_of_one_le_right (norm_nonneg _) (powWeights E hw p.1 i j p.2)

/-- Exact regrouping of the absolutely convergent actual path series
into the original numerical matrix powers. -/
theorem entryCoef_tsum (c : ℕ→ℂ) (E : PathMatrix n n) (q : ℝ)
    (hq : 0 ≤ q) (hl : q<1) (hE : PathBoth E q) (hc : ∀ k,‖c k‖≤1)
    (hw : WeightsGEOne E) (i j : n) :
    (∑' p : SeriesEntry E i j, entryCoef c E i j p)=
      ∑' k, c k*((signed E)^k) i j := by
  rw [(entryCoef_summable c E q hq hl hE hc hw i j).tsum_sigma]
  apply tsum_congr
  intro k
  letI := (powPath E k).finite i j
  rw [tsum_fintype,← powPath_signed E k]
  simp only [entryCoef,signed,Finset.mul_sum]

end
end OriginalActualCompletePathMatrix948
#print axioms OriginalActualCompletePathMatrix948.powWeights
#print axioms OriginalActualCompletePathMatrix948.rowSeriesPrice_summable
#print axioms OriginalActualCompletePathMatrix948.rowSeriesPrice_bound
#print axioms OriginalActualCompletePathMatrix948.entryCoef_summable
#print axioms OriginalActualCompletePathMatrix948.entryCoef_tsum
