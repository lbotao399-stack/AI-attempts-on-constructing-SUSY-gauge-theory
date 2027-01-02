import Paper.SelectedMinor

/-! # Opposite chiralities and a quaternionic two by two block

Select two colors independently, one at each insertion. The square
of the corresponding coefficient is det D times the square of the
norm of the first row of the off-diagonal propagator block squared. -/

namespace Paper.PairFlip
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+}

def left (x : Lattice N) (a : Fin 3) (j : Fin 2) : Component N := (x,j.castAdd 2,a)
def right (y : Lattice N) (b : Fin 3) (j : Fin 2) : Component N := (y,j.natAdd 2,b)

variable (x y : Lattice N) (a b : Fin 3)

def both : Fin 2 ⊕ Fin 2 → Component N := Sum.elim (left x a) (right y b)

lemma injective : Function.Injective (both x y a b) := by
  intro i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [both,left,right]

lemma selected_mask :
    mask (pairs N) {(x,a,true),(y,b,false)} =
    (restrict (both x y a b))ᵀ*restrict (both x y a b) := by
  let f := both x y a b
  have e (p : Component N) : ((pairs N).symm p).1 ∈
      ({(x,a,true),(y,b,false)} : Finset (Pair N)) ↔ ∃ j, f j=p := by
    obtain ⟨z,s,c⟩ := p
    fin_cases s <;> simp [pairs,f,both,left,right,Sum.exists,Fin.exists_fin_two,eq_comm]
  ext p q
  rw [mask,diagonal_apply,Matrix.mul_apply]
  by_cases h : p=q
  · subst q
    rw [if_pos rfl]
    split
    · rename_i t
      obtain ⟨j,rfl⟩ := (e p).mp t
      rw [Finset.sum_eq_single j]
      · simp [restrict,f]
      · intro i _ ne
        simp [restrict,f,(injective x y a b).eq_iff,ne]
      simp
    · rename_i t
      have d (j) : f j ≠ p := fun z => t ((e p).mpr ⟨j,z⟩)
      exact (Finset.sum_eq_zero (fun i _ => by
        simp [restrict,show both x y a b i ≠ p from d i])).symm
  rw [if_neg h]
  symm
  apply Finset.sum_eq_zero
  intro i _
  by_cases k : both x y a b i=p <;> simp [restrict,k,h]

variable (K : FieldOp N)

lemma same (h : onSpin gammaFive * K + K * onSpin gammaFive=0) :
    K.submatrix (left x a) (left x a)=0 ∧ K.submatrix (right y b) (right y b)=0 := by
  have e (w : Lattice N) (i j : Fin 4) (c : Fin 3) :=
    congrArg (fun M : FieldOp N => M (w,i,c) (w,j,c)) h
  simp only [Matrix.add_apply,spin_left,spin_right,Matrix.zero_apply] at e
  constructor
  · ext i j
    have t := e x (i.castAdd 2) (j.castAdd 2) a
    fin_cases i <;> fin_cases j <;> simp [gammaFive,Fin.sum_univ_four] at t <;>
      exact t
  · ext i j
    have t := e y (i.natAdd 2) (j.natAdd 2) b
    fin_cases i <;> fin_cases j <;> simp [gammaFive,Fin.sum_univ_four] at t <;>
      exact t

def block : Matrix (Fin 2) (Fin 2) ℂ := K.submatrix (left x a) (right y b)

lemma off (h : onSpin gammaFive * K + K * onSpin gammaFive=0)
    (q : star K = -K) :
    K.submatrix (both x y a b) (both x y a b) =
      fromBlocks 0 (block x y a b K) (-(block x y a b K)ᴴ) 0 := by
  have e := same x y a b K h
  have t : -(block x y a b K)ᴴ = K.submatrix (right y b) (left x a) := by
    rw [block,conjTranspose_submatrix,← Matrix.star_eq_conjTranspose,q,submatrix_neg,
      Pi.neg_apply,Pi.neg_apply,neg_neg]
  rw [t]
  have k : K.submatrix (both x y a b) (both x y a b) =
      fromBlocks (K.submatrix (left x a) (left x a)) (block x y a b K)
        (K.submatrix (right y b) (left x a)) (K.submatrix (right y b) (right y b)) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> rfl
  rw [k,e.1,e.2]

def row : ℝ := Complex.normSq (K (x,0,a) (y,2,b)) + Complex.normSq (K (x,0,a) (y,3,b))

lemma block_det (q : onSpin realForm * K.map star = K * onSpin realForm) :
    (block x y a b K).det = (row x y a b K : ℂ) := by
  have e (s : Fin 4) := congrArg (fun M : FieldOp N => M (x,1,a) (y,s,b)) q
  simp only [spin_left,spin_right] at e
  have h := e 2
  have t := e 3
  simp [realForm,Fin.sum_univ_four] at h t
  rw [det_fin_two]
  change K (x,0,a) (y,2,b) * K (x,1,a) (y,3,b) -
    K (x,0,a) (y,3,b) * K (x,1,a) (y,2,b) = _
  rw [← h,← t,row,mul_neg,sub_neg_eq_add,
    Complex.mul_conj,Complex.mul_conj,Complex.ofReal_add]

end
end Paper.PairFlip
