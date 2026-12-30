import OriginalActualThreeListArgumentMatrices948

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
open scoped BigOperators Matrix
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948

namespace OriginalActualSpinThreeListPrice948

abbrev SpinMat := Matrix (Fin 4) (Fin 4) ℂ

/-- Literal upstream grading and spinJ rows of YM/CF/Lattice/Cliff.lean
as in NativeDonorSpinMatrix947, original spin order. -/
noncomputable def plusSpin : SpinMat := fun i j => if (i.val = j.val) ∧ (i.val < 2) then 1 else 0
noncomputable def minusSpin : SpinMat := fun i j => if (i.val = j.val) ∧ (2 ≤ i.val) then 1 else 0
noncomputable def jSpin : SpinMat := fun i j =>
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 3) then 1
  else if (i.val = 1 ∧ j.val = 0) ∨ (i.val = 3 ∧ j.val = 2) then -1 else 0

theorem jSpin_literal : jSpin = !![0,1,0,0;-1,0,0,0;0,0,0,1;0,0,-1,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem plusSpin_literal : plusSpin = !![1,0,0,0;0,1,0,0;0,0,0,0;0,0,0,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem minusSpin_literal : minusSpin = !![0,0,0,0;0,0,0,0;0,0,1,0;0,0,0,1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem plusSpin_transpose : plusSpinᵀ=plusSpin := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem jSpin_transpose : jSpinᵀ= -jSpin := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jSpin]

theorem minus_j_comm : minusSpin*jSpin=jSpin*minusSpin := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [minusSpin,jSpin, Matrix.mul_apply, Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Fin.val_ofNat', Fin.val_natCast]

theorem minus_plus_zero : minusSpin*plusSpin=0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [minusSpin,plusSpin, Matrix.mul_apply, Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Fin.val_ofNat', Fin.val_natCast]

theorem plusSpin_bound : BothBound plusSpin 1 := by
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [plusSpin, Matrix.transpose_apply, Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Fin.val_ofNat', Fin.val_natCast]

theorem minusSpin_bound : BothBound minusSpin 1 := by
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [minusSpin, Matrix.transpose_apply, Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Fin.val_ofNat', Fin.val_natCast]

theorem jSpin_bound : BothBound jSpin 1 := by
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [jSpin, Matrix.transpose_apply, Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Fin.val_ofNat', Fin.val_natCast]

section SiteColor
variable {σ : Type*} [DecidableEq σ] [Fintype σ]
/-- Native spin operation is site/color diagonal; σ is the literal finite
site × adjoint color roster, ordering permutation immaterial to row sums. -/
noncomputable def liftSpin (A : SpinMat) : Matrix (σ × Fin 4) (σ × Fin 4) ℂ :=
  fun i j => if i.1=j.1 then A i.2 j.2 else 0

omit [Fintype σ] in
theorem liftSpin_transpose (A : SpinMat) :
    (liftSpin (σ:=σ) A)ᵀ = liftSpin Aᵀ := by
  ext i j
  simp [liftSpin, Matrix.transpose_apply, eq_comm]

omit [Fintype σ] in
theorem liftSpin_neg (A : SpinMat) : liftSpin (σ:=σ) (-A) = -liftSpin A := by
  ext i j
  by_cases h : i.1=j.1 <;> simp [liftSpin,h]

omit [Fintype σ] in
theorem liftSpin_zero : liftSpin (σ:=σ) 0 = 0 := by
  ext i j; simp [liftSpin]

theorem liftSpin_mul (A B : SpinMat) :
    liftSpin (σ:=σ) (A*B) = liftSpin A * liftSpin B := by
  ext i j
  rcases i with ⟨u,i⟩
  rcases j with ⟨v,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : u=v
  · subst v
    simp only [liftSpin, Prod.fst, Prod.snd, if_pos rfl, Matrix.mul_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp [eq_comm, apply_ite]
  · simp only [liftSpin, Prod.fst, Prod.snd, if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : u=x
    · subst x
      simp [h]
    · simp [hx]

theorem liftSpin_bound (A : SpinMat) (b : ℝ) (hA : BothBound A b) :
    BothBound (liftSpin (σ:=σ) A) b := by
  constructor
  · intro i
    rcases i with ⟨u,i⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa [liftSpin, apply_ite, eq_comm] using hA.1 i
  · intro j
    rcases j with ⟨v,j⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa [liftSpin, Matrix.transpose_apply, apply_ite, eq_comm] using hA.2 j

noncomputable abbrev nativePlus := liftSpin (σ:=σ) plusSpin
noncomputable abbrev nativeMinus := liftSpin (σ:=σ) minusSpin
noncomputable abbrev nativeJ := liftSpin (σ:=σ) jSpin

theorem actual_raw_native_CAR (M : Matrix (σ × Fin 4) (σ × Fin 4) ℂ) :
    orderedContract M (rawCreation nativePlus nativeJ) (rawRemoval nativeMinus) +
      (orderedContract M (rawCreation nativePlus nativeJ) (rawRemoval nativeMinus))ᵀ = 0 := by
  apply raw_centered_contract_skew
  · rw [liftSpin_transpose, plusSpin_transpose]
  · rw [liftSpin_transpose, jSpin_transpose, liftSpin_neg]
  · rw [← liftSpin_mul, minus_j_comm, liftSpin_mul]
  · rw [← liftSpin_mul, minus_plus_zero, liftSpin_zero]

/-- All original raw spin/charge row bounds now exact native matrices;
only the genuine physical P1_ext and compatible M kernel bounds remain inputs. -/
theorem actual_native_three_list_price
    (P M : Matrix (σ × Fin 4) (σ × Fin 4) ℂ) (p b h a : ℝ)
    (hp : 0 ≤ p) (hb : 0 < b) (hh : 0 < h)
    (hP : BothBound P p) (hPc : BothBound (1-P) p)
    (hM : BothBound M b) (hMc : BothBound (1-M) b)
    (i : ActualSlots (σ × Fin 4)) :
    let x := (1:ℝ)*1+(p+1)
    let y := (1:ℝ)+(p+1)
    a + (∑ j, ‖OriginalOffcapInheritedThreeListPair948.continuedPair actualSide
      (orderedContract M (actualCreation nativePlus nativeJ P) (actualRemoval nativeMinus P)) i j‖) /
      ((Real.sqrt (2*(2*(y*b*x)))/h)*h^2) + Real.sqrt (2*(2*(y*b*x)))/h
      ≤ a + 2*(Real.sqrt (2*(2*(y*b*x)))/h) := by
  exact actual_full_three_list_price nativePlus nativeMinus nativeJ P M 1 1 1 p b h a
    (by norm_num) (by norm_num) (by norm_num) hp hb hh
    (liftSpin_bound plusSpin 1 plusSpin_bound) (liftSpin_bound minusSpin 1 minusSpin_bound)
    (liftSpin_bound jSpin 1 jSpin_bound) hP hPc hM hMc i

end SiteColor
end OriginalActualSpinThreeListPrice948

#print axioms OriginalActualSpinThreeListPrice948.minus_j_comm
#print axioms OriginalActualSpinThreeListPrice948.liftSpin_mul
#print axioms OriginalActualSpinThreeListPrice948.liftSpin_bound
#print axioms OriginalActualSpinThreeListPrice948.actual_raw_native_CAR
#print axioms OriginalActualSpinThreeListPrice948.actual_native_three_list_price
