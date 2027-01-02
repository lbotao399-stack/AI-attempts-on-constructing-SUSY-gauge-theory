import ActualOldNativeRatioResidualWeightedCap432
import ActualOldNativeSelectedGramBindingUnified432
/-! True own-window symmetric covariance and its literal original
selected/used principal submatrix. Uniform row/column cap inherited
from actual own Rtilde, no independent covariance fit. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851
 XuGap.ActualPrincipalPathPower851 XuGap.ActualPhysicalWindowDecay851
open scoped Matrix BigOperators
noncomputable section
variable {I G R:Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype R]
theorem actualOldNativeSubmatrixRowPrice432(C:Matrix G G ℝ)(B:ℝ)(e:I↪G)
    (hR:∀i:G,∑j:G,|C i j|≤B)(hC:∀j:G,∑i:G,|C i j|≤B):
    (∀i:I,∑j:I,|(C.submatrix e e) i j|≤B) ∧ (∀j:I,∑i:I,|(C.submatrix e e) i j|≤B):=by
  constructor
  · intro i
    calc
      _=∑j∈Finset.univ.map e,|C (e i) j|:=by rw [Finset.sum_map];rfl
      _≤∑j:G,|C (e i) j|:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)
      _≤B:=hR (e i)
  · intro j
    calc
      _=∑i∈Finset.univ.map e,|C i (e j)|:=by rw [Finset.sum_map];rfl
      _≤∑i:G,|C i (e j)|:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)
      _≤B:=hC (e j)

theorem actualOldNativeSelectedCovarianceRowPrice432(w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i)(d:G→G→ℝ)(σ B:ℝ)(hσ:0≤σ)(hd:∀i j,0≤d i j)
    (hsym:∀i j,d i j=d j i)
    (hR:actualOldNativeWeightBoth432 d σ (actualRtilde (fullSelectedGram w A) O 0) B):
    (∀i:I,∑j:I,|w.cov A i j|≤B)∧(∀j:I,∑i:I,|w.cov A i j|≤B):=by
  let C:=actualSymCovariance (fullSelectedGram w A) O
  have hW:actualOldNativeWeightBoth432 d σ C B:=actualOldNativeWeightBothSym432 d σ hsym _ B hR
  have h1(i j:G):|C i j|≤weightAbs d σ C i j:=by
    unfold weightAbs
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hσ (hd i j)))
  have hRow(i:G):∑j:G,|C i j|≤B:=(Finset.sum_le_sum (fun j _=>h1 i j)).trans (hW.1 i)
  have hCol(j:G):∑i:G,|C i j|≤B:=(Finset.sum_le_sum (fun i _=>h1 i j)).trans (hW.2 j)
  rw [actualSelectedCovSubmatrix w A O hO]
  exact actualOldNativeSubmatrixRowPrice432 C B w.loc hRow hCol
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSubmatrixRowPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedCovarianceRowPrice432
