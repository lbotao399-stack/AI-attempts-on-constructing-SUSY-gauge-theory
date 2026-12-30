import OriginalOffcapInheritedThreeListPair948

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
open scoped BigOperators Matrix

namespace OriginalActualRectangularThreeListContraction948

variable {f s : Type*} [Fintype f] [DecidableEq f]

/-- Rectangular (7) on literal linear canonical letters. X stores creation
argument columns, Y stores continued removal rows. M is the SAME oblique
occupied transfer. Order i then j gives y_j M x_i + y_i (1−M) x_j. -/
noncomputable def orderedContract (M : Matrix f f ℂ)
    (X : Matrix f s ℂ) (Y : Matrix s f ℂ) : Matrix s s ℂ :=
  (Y*M*X)ᵀ + Y*(1-M)*X

theorem rectangular_pair_CAR (M : Matrix f f ℂ)
    (X : Matrix f s ℂ) (Y : Matrix s f ℂ) :
    orderedContract M X Y + (orderedContract M X Y)ᵀ = Y*X+(Y*X)ᵀ := by
  have h : Y*M*X + Y*(1-M)*X = Y*X := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    abel
  unfold orderedContract
  calc
    (Y*M*X)ᵀ + Y*(1-M)*X + ((Y*M*X)ᵀ + Y*(1-M)*X)ᵀ =
        (Y*M*X+Y*(1-M)*X)+(Y*M*X+Y*(1-M)*X)ᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_add]
      abel
    _ = Y*X+(Y*X)ᵀ := by rw [h]

/-- Physical inherited particle/hole argument block uses the actual P1
reference, with P† continued row and 1−P creation column. -/
theorem inherited_mixed_CAR (P M : Matrix f f ℂ) :
    P.conjTranspose*M*(1-P)+P.conjTranspose*(1-M)*(1-P) =
    OriginalOffcapInheritedThreeListPair948.incomingCAR P := by
  rw [OriginalOffcapInheritedThreeListPair948.incomingCAR,
    ← Matrix.add_mul, ← Matrix.mul_add]
  have h : M+(1-M)=1 := by abel
  rw [h, Matrix.mul_one]

theorem inherited_mixed_antisym (P M : Matrix f f ℂ) :
    (1/2 : ℂ) • (P.conjTranspose*M*(1-P)-P.conjTranspose*(1-M)*(1-P)) =
      P.conjTranspose*M*(1-P) -
        (1/2 : ℂ) • OriginalOffcapInheritedThreeListPair948.incomingCAR P := by
  have h := inherited_mixed_CAR P M
  ext i j
  have hij := congrArg (fun Z : Matrix f f ℂ => Z i j) h
  simp only [Matrix.add_apply] at hij
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  linear_combination -(1/2 : ℂ) * hij

/-- Actual intact projected arguments make the inherited mixed
antisymmetrized kernel agree with the original ordered one. -/
theorem inherited_mixed_intact (P M : Matrix f f ℂ)
    (hH : P.conjTranspose=P) (hP : P*P=P) :
    (1/2 : ℂ) • (P.conjTranspose*M*(1-P)-P.conjTranspose*(1-M)*(1-P)) =
      P.conjTranspose*M*(1-P) := by
  rw [inherited_mixed_antisym,
    OriginalOffcapInheritedThreeListPair948.incomingCAR_intact P hH hP,
    smul_zero, sub_zero]

end OriginalActualRectangularThreeListContraction948

namespace OriginalActualRectangularThreeListContraction948

variable {l m n : Type*}

/-- Actual entrywise complete row bound at a fixed anchor.
The supplied complete path rate is additional in physical source; this
formal finite part is the same matrix slot sum before path coefficients. -/
def RowBound [Fintype n] (A : Matrix l n ℂ) (r : ℝ) : Prop :=
  ∀ i, (∑ j, ‖A i j‖) ≤ r

def BothBound [Fintype l] [Fintype n] (A : Matrix l n ℂ) (r : ℝ) : Prop :=
  RowBound A r ∧ RowBound Aᵀ r

theorem rowBound_mul [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) (a b : ℝ)
    (hb : 0 ≤ b) (hA : RowBound A a) (hB : RowBound B b) :
    RowBound (A*B) (a*b) := by
  intro i
  calc
    (∑ j, ‖(A*B) i j‖) ≤ ∑ j, ∑ k, ‖A i k‖*‖B k j‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.mul_apply]
      calc
        ‖∑ k, A i k * B k j‖ ≤ ∑ k, ‖A i k*B k j‖ := norm_sum_le _ _
        _ = ∑ k, ‖A i k‖*‖B k j‖ := by simp only [norm_mul]
    _ = ∑ k, ‖A i k‖ * (∑ j, ‖B k j‖) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ k, ‖A i k‖*b := Finset.sum_le_sum (fun k _ =>
      mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _))
    _ = (∑ k, ‖A i k‖)*b := by rw [Finset.sum_mul]
    _ ≤ a*b := mul_le_mul_of_nonneg_right (hA i) hb

theorem bothBound_mul [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : BothBound A a) (hB : BothBound B b) :
    BothBound (A*B) (a*b) := by
  refine ⟨rowBound_mul A B a b hb hA.1 hB.1, ?_⟩
  rw [Matrix.transpose_mul, mul_comm a b]
  exact rowBound_mul Bᵀ Aᵀ b a ha hB.2 hA.2

theorem rowBound_add [Fintype n] (A B : Matrix l n ℂ) (a b : ℝ)
    (hA : RowBound A a) (hB : RowBound B b) : RowBound (A+B) (a+b) := by
  intro i
  calc
    (∑ j, ‖(A+B) i j‖) ≤ ∑ j, (‖A i j‖+‖B i j‖) :=
      Finset.sum_le_sum (fun j _ => norm_add_le _ _)
    _ = (∑ j, ‖A i j‖)+(∑ j, ‖B i j‖) := Finset.sum_add_distrib
    _ ≤ a+b := add_le_add (hA i) (hB i)

theorem bothBound_add [Fintype l] [Fintype n] (A B : Matrix l n ℂ) (a b : ℝ)
    (hA : BothBound A a) (hB : BothBound B b) : BothBound (A+B) (a+b) := by
  refine ⟨rowBound_add A B a b hA.1 hB.1, ?_⟩
  rw [Matrix.transpose_add]
  exact rowBound_add Aᵀ Bᵀ a b hA.2 hB.2

theorem bothBound_transpose [Fintype l] [Fintype n] (A : Matrix l n ℂ) (a : ℝ)
    (hA : BothBound A a) : BothBound Aᵀ a := by
  refine ⟨hA.2, ?_⟩
  rw [Matrix.transpose_transpose]
  exact hA.1

section RectangularSource
variable {f s : Type*} [Fintype f] [DecidableEq f] [Fintype s]

/-- Bind literal rectangular argument matrices into the shared two-sided
entry cost, before applying the actual three-list continuation price. -/
theorem rectangular_contract_bound (M : Matrix f f ℂ)
    (X : Matrix f s ℂ) (Y : Matrix s f ℂ) (b x y : ℝ)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hM : BothBound M b) (hMc : BothBound (1-M) b)
    (hX : BothBound X x) (hY : BothBound Y y) :
    BothBound (orderedContract M X Y) (2*(y*b*x)) := by
  have h1 := bothBound_mul (Y*M) X (y*b) x (mul_nonneg hy hb) hx
      (bothBound_mul Y M y b hy hb hY hM) hX
  have h2 := bothBound_mul (Y*(1-M)) X (y*b) x (mul_nonneg hy hb) hx
      (bothBound_mul Y (1-M) y b hy hb hY hMc) hX
  have h := bothBound_add (Y*M*X)ᵀ (Y*(1-M)*X) (y*b*x) (y*b*x)
      (bothBound_transpose _ _ h1) h2
  have he : y*b*x+y*b*x=2*(y*b*x) := by ring
  rw [he] at h
  exact h

/-- Actual sender/acceptor anchor price applied to Rectangular (7) matrices,
not to an unrelated supplied pair matrix. -/
theorem rectangular_three_list_price (M : Matrix f f ℂ)
    (X : Matrix f s ℂ) (Y : Matrix s f ℂ)
    (side : s → OriginalOffcapInheritedThreeListPair948.ActualList)
    (b x y h a : ℝ) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hh : 0 < h)
    (hM : BothBound M b) (hMc : BothBound (1-M) b)
    (hX : BothBound X x) (hY : BothBound Y y) (i : s) :
    a + (∑ j, ‖OriginalOffcapInheritedThreeListPair948.continuedPair side
        (orderedContract M X Y) i j‖) /
       ((Real.sqrt (2*(2*(y*b*x)))/h)*h^2) + Real.sqrt (2*(2*(y*b*x)))/h
      ≤ a + 2*(Real.sqrt (2*(2*(y*b*x)))/h) := by
  have hB := rectangular_contract_bound M X Y b x y hb.le hx.le hy.le hM hMc hX hY
  exact OriginalOffcapInheritedThreeListPair948.continuedPair_send_accept_price side
    (orderedContract M X Y) (2*(y*b*x)) h a
    (mul_pos (by norm_num) (mul_pos (mul_pos hy hb) hx)) hh hB.1 hB.2 i

end RectangularSource
end OriginalActualRectangularThreeListContraction948

#print axioms OriginalActualRectangularThreeListContraction948.rectangular_pair_CAR
#print axioms OriginalActualRectangularThreeListContraction948.inherited_mixed_CAR
#print axioms OriginalActualRectangularThreeListContraction948.inherited_mixed_antisym
#print axioms OriginalActualRectangularThreeListContraction948.inherited_mixed_intact
#print axioms OriginalActualRectangularThreeListContraction948.rowBound_mul
#print axioms OriginalActualRectangularThreeListContraction948.bothBound_mul
#print axioms OriginalActualRectangularThreeListContraction948.rectangular_contract_bound
#print axioms OriginalActualRectangularThreeListContraction948.rectangular_three_list_price
