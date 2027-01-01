import OriginalActualThreeListArgumentMatrices948
import OriginalActualRecordPathAssignments851

/-! Actual original Rectangular(7) three-list pair paths explicitly
resolve the two *ordered* contractions, and the two terms of the
same-list off-cap antisymmetrization. A mixed-list pair is not
antisymmetrized; the dead reverse summand has exact zero weight.
These finite occurrence paths preserve both intermediate physical
coordinates. Absolute fitted exponential path bounds remain analytic. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open OriginalActualThreeListArgumentMatrices948
open OriginalActualRectangularThreeListContraction948
open OriginalOffcapInheritedThreeListPair948
open scoped BigOperators Matrix
variable {f : Type*} [Fintype f] [DecidableEq f]
abbrev PairPath (f : Type*) := Bool × Bool × f × f

/-- Two literal terms of the native ordered contraction. -/
def orderedPathTerm (M : Matrix f f ℂ) (X : Matrix f (ActualSlots f) ℂ)
    (Y : Matrix (ActualSlots f) f ℂ) (i j : ActualSlots f)
    (swap : Bool) (u v : f) : ℂ :=
  if swap then Y j u * M u v * X v i
  else Y i u * (1-M) u v * X v j

theorem orderedPathTerm_sum (M : Matrix f f ℂ) (X : Matrix f (ActualSlots f) ℂ)
    (Y : Matrix (ActualSlots f) f ℂ) (i j : ActualSlots f) :
    ∑ p : Bool × f × f, orderedPathTerm M X Y i j p.1 p.2.1 p.2.2 =
      orderedContract M X Y i j := by
  simp [Fintype.sum_prod_type,Fin.sum_univ_two,orderedPathTerm,orderedContract,
    Matrix.add_apply,Matrix.transpose_apply,Matrix.mul_apply,Finset.sum_mul,
    add_comm,add_left_comm,add_assoc]

/-- The literal optional reverse path from continuedPair. It is
zero on mixed labels, exactly -1/2 for same side. -/
def continuedPathTerm (M : Matrix f f ℂ) (X : Matrix f (ActualSlots f) ℂ)
    (Y : Matrix (ActualSlots f) f ℂ) (i j : ActualSlots f)
    (p : PairPath f) : ℂ :=
  if actualSide i=actualSide j then
    if p.1 then -(orderedPathTerm M X Y j i p.2.1 p.2.2.1 p.2.2.2)/2
    else orderedPathTerm M X Y i j p.2.1 p.2.2.1 p.2.2.2/2
  else if p.1 then 0
    else orderedPathTerm M X Y i j p.2.1 p.2.2.1 p.2.2.2

theorem continuedPathTerm_sum (M : Matrix f f ℂ) (X : Matrix f (ActualSlots f) ℂ)
    (Y : Matrix (ActualSlots f) f ℂ) (i j : ActualSlots f) :
    ∑ p : PairPath f,continuedPathTerm M X Y i j p =
      continuedPair actualSide (orderedContract M X Y) i j := by
  classical
  by_cases hc : actualSide i=actualSide j
  · simp only [continuedPathTerm,hc,if_true,continuedPair_same _ _ _ hc,
      PairPath,Fintype.sum_prod_type]
    rw [Finset.sum_bool]
    simp only [Bool.false_eq_true,if_false,Finset.sum_div,←Finset.sum_neg_distrib]
    rw [←Fintype.sum_prod_type,←Fintype.sum_prod_type,orderedPathTerm_sum,
      ←Fintype.sum_prod_type,←Fintype.sum_prod_type,orderedPathTerm_sum]
    ring
  · simp only [continuedPathTerm,hc,if_false,continuedPair_mixed _ _ _ hc,
      PairPath,Fintype.sum_prod_type]
    rw [Finset.sum_bool]
    simp [←Fintype.sum_prod_type,orderedPathTerm_sum]

/-- Exact actual native pair path coefficient for W given a literal
three-list ordered occurrence bank. h^2 is the existing coefficient
normalization: truePairKernel divides by h^2 ONCE. -/
def nativeThreeListPathCoeff {n : ℕ} (slots : Fin n → ActualSlots f)
    (Pplus Pminus J P M : Matrix f f ℂ) (h : ℝ)
    (i j : Fin n) (p : PairPath f) : ℂ :=
  (h:ℂ)^2 * continuedPathTerm M (actualCreation Pplus J P)
    (actualRemoval Pminus P) (slots i) (slots j) p

theorem actual_native_threeList_pair_read {n : ℕ} (slots : Fin n → ActualSlots f)
    (Pplus Pminus J P M : Matrix f f ℂ) (h : ℝ) (hh : 0<h)
    (i j : Fin n) :
    XuGap.ActualRecordPathAssignments851.truePairKernel
      (nativeThreeListPathCoeff slots Pplus Pminus J P M h) h i j =
      continuedPair actualSide
        (orderedContract M (actualCreation Pplus J P) (actualRemoval Pminus P))
        (slots i) (slots j) := by
  unfold XuGap.ActualRecordPathAssignments851.truePairKernel
  unfold nativeThreeListPathCoeff
  have hn : (h:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh.ne')
  simp_rw [mul_comm ((h:ℂ)^2),mul_div_cancel_right₀ _ hn]
  exact continuedPathTerm_sum _ _ _ _ _

#print axioms orderedPathTerm_sum
#print axioms continuedPathTerm_sum
#print axioms actual_native_threeList_pair_read
end Step17Source.Occupied.Marked
