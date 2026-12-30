import SpinSelector

/-! Tensor transfer of one simple scalar plane gap, followed by
the actual four-spin selector on the charged line. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM.CF Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
open scoped ComplexOrder
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def twoGround (g : I → ℂ) (f : J → ℂ) (s : I × J) := g s.1 * f s.2

abbrev ScalarSpin := SpinIdx × Fin 1

def lowSpin : ScalarSpin → ℂ := Pi.single (2,0) 1

def spinGround (g : I → ℂ) : I × ScalarSpin → ℂ := twoGround g lowSpin

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem twoGround_outer (g : I → ℂ) (f : J → ℂ) :
    vecMulVec g (star g) ⊗ₖ vecMulVec f (star f) =
      vecMulVec (twoGround g f) (star (twoGround g f)) := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp [twoGround,Matrix.vecMulVec,star_mul]
  ring

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem gap_sub_left (A B : Op I) (C : Op J) : (A-B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp [sub_mul]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem gap_sub_right (A : Op I) (B C : Op J) : A ⊗ₖ (B-C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp [mul_sub]

omit [DecidableEq I] [DecidableEq J] in
theorem gap_tensor_pos {A : Op I} {B : Op J} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ A ⊗ₖ B :=
  Matrix.nonneg_iff_posSemidef.mpr ((Matrix.nonneg_iff_posSemidef.mp hA).kronecker
    (Matrix.nonneg_iff_posSemidef.mp hB))

omit [DecidableEq I] [DecidableEq J] in
theorem gap_tensor_left {A B : Op I} {C : Op J} (h : A ≤ B) (p : 0 ≤ C) :
    A ⊗ₖ C ≤ B ⊗ₖ C := by
  rw [← sub_nonneg,← gap_sub_left]
  exact gap_tensor_pos (sub_nonneg.mpr h) p

omit [DecidableEq I] [DecidableEq J] in
theorem gap_tensor_right {A : Op I} {B C : Op J} (p : 0 ≤ A) (h : B ≤ C) :
    A ⊗ₖ B ≤ A ⊗ₖ C := by
  rw [← sub_nonneg,← gap_sub_right]
  exact gap_tensor_pos p (sub_nonneg.mpr h)

theorem gap_complement (g : I → ℂ) (n : star g ⬝ᵥ g = 1) :
    0 ≤ 1 - vecMulVec g (star g) := by
  have sa : star (vecMulVec g (star g)) = vecMulVec g (star g) := by
    ext i j
    simp [Matrix.star_apply,Matrix.vecMulVec,mul_comm]
  have h := star_mul_self_nonneg (1 - vecMulVec g (star g))
  rwa [star_sub,star_one,sa,sub_mul,one_mul,mul_sub,mul_one,
    vecMulVec_mul_vecMulVec,n,one_smul,sub_self,sub_zero] at h

theorem plane_gaps (H : Op I) (K : Op J) (g : I → ℂ) (f : J → ℂ)
    (ng : star g ⬝ᵥ g = 1) (nf : star f ⬝ᵥ f = 1)
    (lo : (78/10000:ℝ) • (1:Op I) ≤ H) (lo' : (78/10000:ℝ) • (1:Op J) ≤ K)
    (hi : (228/10000:ℝ) • (1:Op I) - (15/1000:ℝ) • vecMulVec g (star g) ≤ H)
    (hi' : (228/10000:ℝ) • (1:Op J) - (15/1000:ℝ) • vecMulVec f (star f) ≤ K) :
    let L := H ⊗ₖ (1:Op J) + (1:Op I) ⊗ₖ K
    (156/10000:ℝ) • (1:Op (I × J)) ≤ L ∧
    (306/10000:ℝ) • (1:Op (I × J)) - (15/1000:ℝ) •
      vecMulVec (twoGround g f) (star (twoGround g f)) ≤ L := by
  intro L
  have a : (0:Op I) ≤ 1 := zero_le_one
  have b : (0:Op J) ≤ 1 := zero_le_one
  constructor
  · apply le_trans _ (add_le_add (gap_tensor_left lo b) (gap_tensor_right a lo'))
    rw [smul_kronecker,kronecker_smul,one_kronecker_one]
    exact le_of_eq (by module)
  have corr := smul_nonneg (by norm_num : (0:ℝ) ≤ 15/1000)
    (gap_tensor_pos (gap_complement g ng) (gap_complement f nf))
  apply le_trans _ ((sub_le_self _ corr).trans
    (add_le_add (gap_tensor_left hi b) (gap_tensor_right a hi')))
  simp only [gap_sub_left,gap_sub_right,smul_kronecker,kronecker_smul,
    one_kronecker_one,twoGround_outer]
  exact le_of_eq (by module)

theorem selector_low :
    (1:Op ScalarSpin) - vecMulVec lowSpin (star lowSpin) ≤
      Matrix.diagonal (fun s : ScalarSpin => spinWeights s.1) := by
  let d := (Pi.single (3,0) 1 : ScalarSpin → ℂ)
  have a : (1:Op ScalarSpin) - vecMulVec lowSpin (star lowSpin) + vecMulVec d (star d) =
      Matrix.diagonal (fun s : ScalarSpin => spinWeights s.1) := by
    ext ⟨i,j⟩ ⟨x,y⟩
    have e : j = 0 := Subsingleton.elim _ _
    have f : y = 0 := Subsingleton.elim _ _
    subst j y
    fin_cases i <;> fin_cases x <;>
      norm_num [Matrix.one_apply,Matrix.diagonal_apply,vecMulVec,lowSpin,d,
        SpinIdx,spinWeights,Pi.single_apply,Matrix.cons_val_two,Matrix.cons_val_three] <;> simp +decide
    all_goals norm_num
  rw [← a]
  exact le_add_of_nonneg_right
    (nonneg_iff_posSemidef.mpr (Matrix.posSemidef_vecMulVec_self_star d))

theorem selector_tensor (I : Type) [DecidableEq I] :
    (1:Op I) ⊗ₖ Matrix.diagonal (fun s : ScalarSpin => spinWeights s.1) =
      Matrix.diagonal (fun s : I × ScalarSpin => spinWeights s.2.1) := by
  ext ⟨i,j⟩ ⟨x,y⟩
  by_cases hi : i = x <;> by_cases hj : j = y <;>
    simp [hi,hj]

theorem spin_transfer (H : Op I) (g : I → ℂ)
    (lo : (156/10000:ℝ) • (1:Op I) ≤ H)
    (hi : (306/10000:ℝ) • (1:Op I) - (15/1000:ℝ) • vecMulVec g (star g) ≤ H) :
    let L := H ⊗ₖ (1:Op ScalarSpin)
    let p := Matrix.diagonal (fun s : I × ScalarSpin => spinWeights s.2.1)
    (156/10000:ℝ) • (1:Op (I × ScalarSpin)) ≤ L ∧
    (306/10000:ℝ) • (1:Op (I × ScalarSpin)) - (15/1000:ℝ) • p -
      (15/1000:ℝ) • vecMulVec (spinGround g) (star (spinGround g)) ≤ L := by
  intro L p
  have a : (0:Op I) ≤ 1 := zero_le_one
  have b : (0:Op ScalarSpin) ≤ 1 := zero_le_one
  constructor
  · simpa only [smul_kronecker,one_kronecker_one] using gap_tensor_left lo b
  have norm : star lowSpin ⬝ᵥ lowSpin = 1 := by
    simp [lowSpin,dotProduct_single]
  have split := add_le_add
    (gap_tensor_left hi (Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.posSemidef_vecMulVec_self_star lowSpin)))
    (gap_tensor_left lo (gap_complement lowSpin norm))
  rw [← kronecker_add,add_sub_cancel] at split
  have hp := smul_le_smul_of_nonneg_left (gap_tensor_right a selector_low)
    (by norm_num : (0:ℝ) ≤ 15/1000)
  rw [selector_tensor] at hp
  have pstep := sub_le_sub_left hp ((306/10000:ℝ) • (1:Op (I × ScalarSpin)))
  apply le_trans _ split
  apply le_trans (sub_le_sub pstep (le_refl ((15/1000:ℝ) •
    vecMulVec (spinGround g) (star (spinGround g)))))
  simp only [gap_sub_left,gap_sub_right,smul_kronecker,
    one_kronecker_one,twoGround_outer,spinGround]
  exact le_of_eq (by module)

theorem spin_gap (H : Op I) (g : I → ℂ)
    (lo : (156/10000:ℝ) • (1:Op I) ≤ H)
    (hi : (306/10000:ℝ) • (1:Op I) - (15/1000:ℝ) • vecMulVec g (star g) ≤ H)
    (w : I × ScalarSpin → ℂ) (orth : star (spinGround g) ⬝ᵥ w = 0) :
    let L := H ⊗ₖ (1:Op ScalarSpin)
    let p := Matrix.diagonal (fun s : I × ScalarSpin => spinWeights s.2.1)
    (156/10000:ℝ) * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ L *ᵥ w).re ∧
    (306/10000:ℝ) * (star w ⬝ᵥ w).re - (15/1000:ℝ) * (star w ⬝ᵥ p *ᵥ w).re ≤
      (star w ⬝ᵥ L *ᵥ w).re := by
  obtain ⟨a,b⟩ := spin_transfer H g lo hi
  have check (A B : Op (I × ScalarSpin)) (h : A ≤ B) :
      (star w ⬝ᵥ A *ᵥ w).re ≤ (star w ⬝ᵥ B *ᵥ w).re := by
    have h' : 0 ≤ (star w ⬝ᵥ (B-A) *ᵥ w).re :=
      (Matrix.le_iff.mp h).re_dotProduct_nonneg w
    rwa [Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re,sub_nonneg] at h'
  constructor
  · simpa only [Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,Complex.smul_re,
      smul_eq_mul] using check _ _ a
  simpa only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
    Matrix.vecMulVec_mulVec,orth,MulOpposite.op_zero,zero_smul,smul_zero,
    sub_zero,dotProduct_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul] using check _ _ b

#print axioms twoGround_outer
#print axioms gap_sub_left
#print axioms gap_sub_right
#print axioms gap_tensor_pos
#print axioms gap_tensor_left
#print axioms gap_tensor_right
#print axioms gap_complement
#print axioms plane_gaps
#print axioms selector_low
#print axioms selector_tensor
#print axioms spin_transfer
#print axioms spin_gap
end Actual1655.EvenFlux
