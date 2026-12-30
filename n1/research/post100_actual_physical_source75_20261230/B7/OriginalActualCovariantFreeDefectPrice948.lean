import OriginalActualCovariantFreeDefect948
import OriginalActualNativeAdjointChord948
import OriginalActualCompleteThreeListPrice948
import OriginalActualCompleteBandPath948

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualCovariantFreeDefect948
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01
open ActualNativeNonabelianPathStokes948 ActualNativeAdjointChord948
open OriginalActualCompletePathMatrix948
noncomputable section
local instance : NormedAddCommGroup Mat3 := Matrix.frobeniusNormedAddCommGroup

theorem ad_entry_le_frob (A : Mat3) (i j : Fin 3) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h1 : ‖A i j‖^2 ≤ ∑ b, ‖A i b‖^2 :=
    Finset.single_le_sum (f := fun b => ‖A i b‖^2) (fun b _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ b, ‖A i b‖^2) ≤ ∑ a, ∑ b, ‖A a b‖^2 :=
    Finset.single_le_sum (f := fun a => ∑ b, ‖A a b‖^2) (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _)) (Finset.mem_univ i)
  have hpos : 0 ≤ ∑ a, ∑ b, ‖A a b‖^2 :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _))
  nlinarith [Real.sq_sqrt hpos, Real.sqrt_nonneg (∑ a, ∑ b, ‖A a b‖^2), norm_nonneg (A i j)]

theorem ad_diff_entry_le (u v : SU2) (a b : Fin 3) :
    ‖adMatrix u a b-adMatrix v a b‖ ≤ 2*chord u v := by
  have h := ad_entry_le_frob (adMatrix u-adMatrix v) a b
  exact h.trans (adChord_le u v)

variable {k : Type}

/-- This is the actual scalar/spin occurrence coefficient times its
actual FUNDAMENTAL transport discrepancy. It is a positive sum over
original path labels, not a norm of the signed grouped matrix. -/
def chordPrice (W : CovariantPaths k) (Q : k → k → SU2) (i j : k) : ℝ := by
  letI := W.numerical.finite i j
  exact ∑ p, ‖W.numerical.coef i j p‖ * W.numerical.weight i j p *
    chord (W.transport i j p) (Q i j)

theorem groupedPrice_entry (W : CovariantPaths k) (Q : k → k → SU2)
    (i j : k × Fin 3) :
    absPrice (groupedDifference W Q) i j ≤ 2*chordPrice W Q i.1 j.1 := by
  letI := W.numerical.finite i.1 j.1
  simp only [absPrice, groupedDifference, chordPrice, Finset.mul_sum, norm_mul]
  apply Finset.sum_le_sum
  intro p _
  calc
    _ = (‖W.numerical.coef i.1 j.1 p‖ * W.numerical.weight i.1 j.1 p) *
        ‖adMatrix (W.transport i.1 j.1 p) i.2 j.2-adMatrix (Q i.1 j.1) i.2 j.2‖ := by ring
    _ ≤ (‖W.numerical.coef i.1 j.1 p‖ * W.numerical.weight i.1 j.1 p) *
        (2*chord (W.transport i.1 j.1 p) (Q i.1 j.1)) :=
      mul_le_mul_of_nonneg_left (ad_diff_entry_le _ _ _ _)
        (mul_nonneg (norm_nonneg _) (W.numerical.weight_nonneg _ _ _))
    _ = _ := by ring

variable [Fintype k]

/-- Sum the finite native color range once. All original numerical
path weights and full actual transport costs remain at each anchor. -/
theorem groupedPrice_both (W : CovariantPaths k) (Q : k → k → SU2)
    (d : ℝ) (hrow : ∀ i, ∑ j, chordPrice W Q i j ≤ d)
    (hcol : ∀ j, ∑ i, chordPrice W Q i j ≤ d) :
    PathBoth (groupedDifference W Q) (6*d) := by
  constructor
  · intro i
    calc
      (∑ j, absPrice (groupedDifference W Q) i j) ≤ ∑ j : k × Fin 3, 2*chordPrice W Q i.1 j.1 :=
        Finset.sum_le_sum (fun j _ => groupedPrice_entry W Q i j)
      _ = 6*(∑ j, chordPrice W Q i.1 j) := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.card_univ,Fintype.card_fin]
        norm_num
        ring
      _ ≤ 6*d := mul_le_mul_of_nonneg_left (hrow i.1) (by norm_num)
  · intro j
    rw [absPrice_transposePath]
    calc
      (∑ i, (absPrice (groupedDifference W Q))ᵀ j i) ≤ ∑ i : k × Fin 3, 2*chordPrice W Q i.1 j.1 :=
        Finset.sum_le_sum (fun i _ => groupedPrice_entry W Q i j)
      _ = 6*(∑ i, chordPrice W Q i j.1) := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.card_univ,Fintype.card_fin]
        norm_num
        ring
      _ ≤ 6*d := mul_le_mul_of_nonneg_left (hcol j.1) (by norm_num)

/-- Actual grouped curved inverse-square-root source. It requires only
the genuine fundamental chord-price rows of the original ordered
free path pairs (not a separately postulated defect matrix cap). -/
theorem groupedBandPath [DecidableEq k] (W : CovariantPaths k) (Q : k → k → SU2)
    (d : ℝ) (hd : 0 ≤ d) (hq : 6*d<1)
    (hrow : ∀ i, ∑ j, chordPrice (covariantMul W W) Q i j ≤ d)
    (hcol : ∀ j, ∑ i, chordPrice (covariantMul W W) Q i j ≤ d)
    (N : ℕ) :
    PathBoth (powerSeriesPath bandCoeff (groupedDifference (covariantMul W W) Q) N) (1/(1-6*d)) :=
  bandPathBoth _ _ (by positivity) hq (groupedPrice_both _ _ _ hrow hcol) N

end
end XuGap.OriginalActualCovariantFreeDefect948
#print axioms XuGap.OriginalActualCovariantFreeDefect948.ad_diff_entry_le
#print axioms XuGap.OriginalActualCovariantFreeDefect948.groupedPrice_entry
#print axioms XuGap.OriginalActualCovariantFreeDefect948.groupedPrice_both
#print axioms XuGap.OriginalActualCovariantFreeDefect948.groupedBandPath
