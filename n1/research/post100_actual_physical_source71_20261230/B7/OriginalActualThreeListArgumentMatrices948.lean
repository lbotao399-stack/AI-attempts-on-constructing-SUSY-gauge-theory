import OriginalActualRectangularThreeListContraction948
import Mathlib.Data.Matrix.ColumnRowPartitioned

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
open scoped BigOperators Matrix

namespace OriginalActualThreeListArgumentMatrices948
open OriginalActualRectangularThreeListContraction948

section StackedBounds
variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

theorem fromCols_bound (A : Matrix l m ℂ) (B : Matrix l n ℂ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : BothBound A a) (hB : BothBound B b) :
    BothBound (Matrix.fromCols A B) (a+b) := by
  constructor
  · intro i
    rw [Fintype.sum_sum_type]
    simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
    exact add_le_add (hA.1 i) (hB.1 i)
  · intro j
    cases j with
    | inl i =>
      simp only [Matrix.transpose_apply, Matrix.fromCols_apply_inl]
      exact le_trans (hA.2 i) (le_add_of_nonneg_right hb)
    | inr j =>
      simp only [Matrix.transpose_apply, Matrix.fromCols_apply_inr]
      exact le_trans (hB.2 j) (le_add_of_nonneg_left ha)

theorem fromRows_bound (A : Matrix m l ℂ) (B : Matrix n l ℂ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : BothBound A a) (hB : BothBound B b) :
    BothBound (Matrix.fromRows A B) (a+b) := by
  have h := fromCols_bound Aᵀ Bᵀ a b ha hb
      (bothBound_transpose A a hA) (bothBound_transpose B b hB)
  have ht : (Matrix.fromCols Aᵀ Bᵀ)ᵀ = Matrix.fromRows A B := by
    ext i j
    cases i <;> rfl
  rw [← ht]
  exact bothBound_transpose _ _ h

theorem zero_bound : BothBound (0 : Matrix l n ℂ) 0 := by
  constructor <;> intro i <;> simp

end StackedBounds

section ActualArguments
variable {f : Type*} [Fintype f] [DecidableEq f]

/-- The actual three disjoint signed-coordinate lists. Raw has one
centered X_i per fine coordinate; inherited and comparison each have
particle and hole slots. -/
abbrev SignedSlot (f : Type*) := Sum f f
abbrev ActualSlots (f : Type*) := Sum f (Sum (SignedSlot f) (SignedSlot f))

def actualSide : ActualSlots f → OriginalOffcapInheritedThreeListPair948.ActualList
  | .inl _ => .raw
  | .inr (.inl _) => .inherited
  | .inr (.inr _) => .comparison

/-- Original Words (1): X=P_+ J a†+P_- a.
Rows are linear canonical coordinates; creation argument vectors are columns. -/
noncomputable def rawCreation (Pplus J : Matrix f f ℂ) : Matrix f f ℂ := (Pplus*J)ᵀ
noncomputable def rawRemoval (Pminus : Matrix f f ℂ) : Matrix f f ℂ := Pminus

noncomputable def inheritedCreation (P : Matrix f f ℂ) : Matrix f (SignedSlot f) ℂ :=
  Matrix.fromCols (1-P) 0
noncomputable def inheritedRemoval (P : Matrix f f ℂ) : Matrix (SignedSlot f) f ℂ :=
  Matrix.fromRows 0 P.conjTranspose
noncomputable def comparisonCreation : Matrix f (SignedSlot f) ℂ := Matrix.fromCols 1 0
noncomputable def comparisonRemoval : Matrix (SignedSlot f) f ℂ := Matrix.fromRows 0 1

/-- Actual raw/incoming/comparison argument maps in their literal order. -/
noncomputable def actualCreation (Pplus J P : Matrix f f ℂ) : Matrix f (ActualSlots f) ℂ :=
  Matrix.fromCols (rawCreation Pplus J)
    (Matrix.fromCols (inheritedCreation P) comparisonCreation)
noncomputable def actualRemoval (Pminus P : Matrix f f ℂ) : Matrix (ActualSlots f) f ℂ :=
  Matrix.fromRows (rawRemoval Pminus)
    (Matrix.fromRows (inheritedRemoval P) comparisonRemoval)

omit [DecidableEq f] in
/-- Raw centered signed X_i's anticommute as in actual Words; never insert
an extra ordinary uncentered contact. These are the physical spin identities. -/
theorem raw_centered_cross_zero (Pplus Pminus J : Matrix f f ℂ)
    (hT : Pplusᵀ=Pplus) (hJ : Jᵀ= -J)
    (hcomm : Pminus*J=J*Pminus) (hcomp : Pminus*Pplus=0) :
    rawRemoval Pminus * rawCreation Pplus J = 0 := by
  unfold rawCreation rawRemoval
  rw [Matrix.transpose_mul, hT, hJ, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc Pminus J Pplus, hcomm, Matrix.mul_assoc J Pminus Pplus,
    hcomp, Matrix.mul_zero, neg_zero]

theorem raw_centered_contract_skew (M Pplus Pminus J : Matrix f f ℂ)
    (hT : Pplusᵀ=Pplus) (hJ : Jᵀ= -J)
    (hcomm : Pminus*J=J*Pminus) (hcomp : Pminus*Pplus=0) :
    orderedContract M (rawCreation Pplus J) (rawRemoval Pminus) +
      (orderedContract M (rawCreation Pplus J) (rawRemoval Pminus))ᵀ = 0 := by
  rw [rectangular_pair_CAR,
    raw_centered_cross_zero Pplus Pminus J hT hJ hcomm hcomp,
    Matrix.transpose_zero, add_zero]

omit [DecidableEq f] in
/-- Row/column absolute bounds survive the actual removal-row adjoint. -/
theorem projection_adjoint_bound (P : Matrix f f ℂ) (b : ℝ)
    (hP : BothBound P b) : BothBound P.conjTranspose b := by
  constructor
  · intro i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hP.2 i
  · intro j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hP.1 j

omit [DecidableEq f] in
/-- The actual raw linear spin argument is a true matrix product. -/
theorem raw_creation_bound (Pplus J : Matrix f f ℂ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hPplus : BothBound Pplus a)
    (hJ : BothBound J b) : BothBound (rawCreation Pplus J) (a*b) :=
  bothBound_transpose _ _ (bothBound_mul Pplus J a b ha hb hPplus hJ)

/-- Actual inherited/comparison zero columns add no unsigned source cost. -/
theorem inherited_creation_bound (P : Matrix f f ℂ) (b : ℝ)
    (hb : 0 ≤ b) (hP : BothBound (1-P) b) : BothBound (inheritedCreation P) b := by
  simpa [inheritedCreation] using fromCols_bound (1-P) (0 : Matrix f f ℂ)
    b 0 hb (by norm_num) hP zero_bound

omit [DecidableEq f] in
theorem inherited_removal_bound (P : Matrix f f ℂ) (b : ℝ)
    (hb : 0 ≤ b) (hP : BothBound P b) : BothBound (inheritedRemoval P) b := by
  simpa [inheritedRemoval] using fromRows_bound (0 : Matrix f f ℂ) P.conjTranspose
    0 b (by norm_num) hb zero_bound (projection_adjoint_bound P b hP)

theorem canonical_identity_bound : BothBound (1 : Matrix f f ℂ) 1 := by
  constructor
  · intro i
    simp [Matrix.one_apply, apply_ite]
  · intro j
    simp [Matrix.transpose_one, Matrix.one_apply, apply_ite]

theorem comparison_creation_bound :
    BothBound (comparisonCreation : Matrix f (SignedSlot f) ℂ) 1 := by
  simpa [comparisonCreation] using fromCols_bound (1 : Matrix f f ℂ) (0 : Matrix f f ℂ)
    1 0 (by norm_num) (by norm_num) canonical_identity_bound zero_bound

theorem comparison_removal_bound :
    BothBound (comparisonRemoval : Matrix (SignedSlot f) f ℂ) 1 := by
  simpa [comparisonRemoval] using fromRows_bound (0 : Matrix f f ℂ) (1 : Matrix f f ℂ)
    0 1 (by norm_num) (by norm_num) zero_bound canonical_identity_bound

/-- The full actual stacked source's row/column norm. Raw bounds are supplied
from fixed actual spin/unit rows, inherited from actual offcap projection,
comparison from literal canonical identity. -/
theorem actual_argument_bound (Pplus Pminus J P : Matrix f f ℂ)
    (xr xi xc yr yi yc : ℝ)
    (hxr0 : 0 ≤ xr) (hxi0 : 0 ≤ xi) (hxc0 : 0 ≤ xc)
    (hyr0 : 0 ≤ yr) (hyi0 : 0 ≤ yi) (hyc0 : 0 ≤ yc)
    (hxr : BothBound (rawCreation Pplus J) xr)
    (hxi : BothBound (inheritedCreation P) xi)
    (hxc : BothBound (comparisonCreation : Matrix f (SignedSlot f) ℂ) xc)
    (hyr : BothBound (rawRemoval Pminus) yr)
    (hyi : BothBound (inheritedRemoval P) yi)
    (hyc : BothBound (comparisonRemoval : Matrix (SignedSlot f) f ℂ) yc) :
    BothBound (actualCreation Pplus J P) (xr+(xi+xc)) ∧
    BothBound (actualRemoval Pminus P) (yr+(yi+yc)) := by
  constructor
  · exact fromCols_bound _ _ xr (xi+xc) hxr0 (add_nonneg hxi0 hxc0) hxr
      (fromCols_bound _ _ xi xc hxi0 hxc0 hxi hxc)
  · exact fromRows_bound _ _ yr (yi+yc) hyr0 (add_nonneg hyi0 hyc0) hyr
      (fromRows_bound _ _ yi yc hyi0 hyc0 hyi hyc)

/-- Full literal three-list sender price from actual native spin and
projected transfer matrices. The numeric primitive row/col bounds are
inputs from the true path estimates, not inferred from matrix syntax. -/
theorem actual_full_three_list_price (Pplus Pminus J P M : Matrix f f ℂ)
    (rp rm sj p b h a : ℝ)
    (hrp : 0 ≤ rp) (hrm : 0 ≤ rm) (hsj : 0 ≤ sj) (hp : 0 ≤ p)
    (hb : 0 < b) (hh : 0 < h)
    (hPplus : BothBound Pplus rp) (hPminus : BothBound Pminus rm)
    (hJ : BothBound J sj) (hP : BothBound P p) (hPc : BothBound (1-P) p)
    (hM : BothBound M b) (hMc : BothBound (1-M) b) (i : ActualSlots f) :
    let x := rp*sj+(p+1)
    let y := rm+(p+1)
    a + (∑ j, ‖OriginalOffcapInheritedThreeListPair948.continuedPair actualSide
      (orderedContract M (actualCreation Pplus J P) (actualRemoval Pminus P)) i j‖) /
      ((Real.sqrt (2*(2*(y*b*x)))/h)*h^2) + Real.sqrt (2*(2*(y*b*x)))/h
      ≤ a + 2*(Real.sqrt (2*(2*(y*b*x)))/h) := by
  dsimp
  obtain ⟨hX,hY⟩ := actual_argument_bound Pplus Pminus J P
    (rp*sj) p 1 rm p 1 (mul_nonneg hrp hsj) hp (by norm_num)
    hrm hp (by norm_num) (raw_creation_bound Pplus J rp sj hrp hsj hPplus hJ)
    (inherited_creation_bound P p hp hPc) comparison_creation_bound hPminus
    (inherited_removal_bound P p hp hP) comparison_removal_bound
  exact rectangular_three_list_price M (actualCreation Pplus J P) (actualRemoval Pminus P)
    actualSide b (rp*sj+(p+1)) (rm+(p+1)) h a hb
    (by nlinarith [mul_nonneg hrp hsj]) (by linarith) hh hM hMc hX hY i

end ActualArguments
end OriginalActualThreeListArgumentMatrices948

#print axioms OriginalActualThreeListArgumentMatrices948.fromCols_bound
#print axioms OriginalActualThreeListArgumentMatrices948.fromRows_bound
#print axioms OriginalActualThreeListArgumentMatrices948.raw_centered_cross_zero
#print axioms OriginalActualThreeListArgumentMatrices948.raw_centered_contract_skew
#print axioms OriginalActualThreeListArgumentMatrices948.actual_argument_bound

#print axioms OriginalActualThreeListArgumentMatrices948.inherited_creation_bound
#print axioms OriginalActualThreeListArgumentMatrices948.inherited_removal_bound
#print axioms OriginalActualThreeListArgumentMatrices948.comparison_creation_bound
#print axioms OriginalActualThreeListArgumentMatrices948.comparison_removal_bound

#print axioms OriginalActualThreeListArgumentMatrices948.actual_full_three_list_price
