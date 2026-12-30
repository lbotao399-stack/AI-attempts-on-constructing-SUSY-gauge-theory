import ScaleTests

/-! The three ordered gamma pairs on a charged one-color spinor.
The unnormalized low vector only determines a hyperplane. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2800000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat Matrix
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

def matchingLow (m : Matching) (s : ScalarSpin) : ℂ :=
  (match m with
  | .direct => ![0,0,1,0]
  | .crossing => ![0,0,1,Complex.I]
  | .outside => ![0,0,1,1] : SpinIdx → ℂ) s.1

def matchingHigh (m : Matching) (s : ScalarSpin) : ℂ :=
  (match m with
  | .direct => ![0,0,0,1]
  | .crossing => ![0,0,1,-Complex.I]
  | .outside => ![0,0,1,-1] : SpinIdx → ℂ) s.1

def spinFactor : Matching → ℝ
  | .direct => 1
  | _ => 1/2

def pickSpin (m : Matching) (u : ScalarSpin → ℂ) :=
  spinFactor m • vecMulVec u (star u)

def matchingSelect (m : Matching) : Op ScalarSpin :=
  let G := fun i => gammaOp (matchingAxis m i)
  ((1/2:ℝ) • (1 + Complex.I • (G 0 * G 1)) +
    (1/2:ℝ) • (1 + Complex.I • (G 2 * G 3))) ⊗ₖ (1:Op (Fin 1))

theorem matching_select (m : Matching) :
    matchingSelect m = 1 - pickSpin m (matchingLow m) + pickSpin m (matchingHigh m) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have e : a = b := Subsingleton.elim _ _
  subst b
  cases m <;> fin_cases i <;> fin_cases j <;>
    norm_num [matchingSelect,matchingAxis,matchingLow,matchingHigh,spinFactor,pickSpin,
      Matrix.mul_apply,Fin.sum_univ_succ,SpinIdx,Matrix.one_apply,gammaOp,vecMulVec,
      Complex.real_smul,Matrix.cons_val_two,Matrix.cons_val_three,Complex.I_mul_I]

theorem matching_pick_pos (m : Matching) (u : ScalarSpin → ℂ) : 0 ≤ pickSpin m u :=
  smul_nonneg (show 0 ≤ spinFactor m by cases m <;> norm_num [spinFactor])
    (nonneg_iff_posSemidef.mpr (Matrix.posSemidef_vecMulVec_self_star u))

theorem matching_rest (m : Matching) : 0 ≤ 1 - pickSpin m (matchingLow m) := by
  let u : ScalarSpin → ℂ := fun s => ![1,0,0,0] s.1
  let v : ScalarSpin → ℂ := fun s => ![0,1,0,0] s.1
  have e : 1 - pickSpin m (matchingLow m) =
      vecMulVec u (star u) + vecMulVec v (star v) + pickSpin m (matchingHigh m) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    have e : a = b := Subsingleton.elim _ _
    subst b
    cases m <;> fin_cases i <;> fin_cases j <;>
      norm_num [u,v,matchingLow,matchingHigh,spinFactor,pickSpin,SpinIdx,
        Matrix.one_apply,vecMulVec,Complex.real_smul,Matrix.cons_val_two,
        Matrix.cons_val_three,Complex.I_mul_I]
  rw [e]
  exact add_nonneg (add_nonneg
    (nonneg_iff_posSemidef.mpr (Matrix.posSemidef_vecMulVec_self_star u))
    (nonneg_iff_posSemidef.mpr (Matrix.posSemidef_vecMulVec_self_star v)))
    (matching_pick_pos _ _)

variable {N : Side}

theorem matching_selector (m : Matching) :
    spinSelector (oriented N m 0) = (1:Op (Site N)) ⊗ₖ matchingSelect m := by
  let G := fun i => gammaOp (matchingAxis m i)
  let S := spin N (Fin 1)
  change (1/2 : ℝ) • (1 + Complex.I • (S (G 0) * S (G 1))) +
    (1/2 : ℝ) • (1 + Complex.I • (S (G 2) * S (G 3))) = _
  unfold S
  rw [spin_mul,spin_mul,spin,spin,jump_replicate,jump_replicate]
  simp only [matchingSelect,G,Matrix.add_kronecker,Matrix.smul_kronecker,Matrix.kronecker_add,
    Matrix.kronecker_smul,Matrix.one_kronecker_one]

theorem matchingLow_chir (m : Matching) (u : Site N → ℂ) :
    (oriented N m 0).chir *ᵥ twoGround u (matchingLow m) = -twoGround u (matchingLow m) := by
  change spin N (Fin 1) grading *ᵥ _ = _
  funext ⟨x,i,a⟩
  have ea : a = 0 := Subsingleton.elim _ _
  subst a
  simp only [spin,jump_replicate,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul]
  cases m <;> fin_cases i <;>
    simp [grading,matchingLow,twoGround,SpinIdx,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three]

#print axioms matching_select
#print axioms matching_pick_pos
#print axioms matching_rest
#print axioms matching_selector
#print axioms matchingLow_chir
end Actual1655.EvenFlux
