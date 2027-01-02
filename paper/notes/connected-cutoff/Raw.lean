import Paper.Grassmann
import YM.CF.Fock.CAR

/-! # Linear CAR sources in the native finite Fock algebra

The port's remove is conjugate-linear in its ket argument. The source uses
linear coefficients on the annihilators, so the mixed form below is bilinear. -/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
attribute [local instance] opCStarAlgebra
variable {n : Type*} [LinearOrder n] [Fintype n]

def creators : (n → ℂ) →ₗ[ℂ] FC n where
  toFun v := ∑ i, v i • put i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum,mul_smul]

def erasers : (n → ℂ) →ₗ[ℂ] FC n where
  toFun v := ∑ i, v i • takeF i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum,mul_smul]

theorem mixed_linear (v w : n → ℂ) :
    antiB (erasers v) (creators w) = (v ⬝ᵥ w) • 1 := by
  change antiB (∑ i, v i • takeF i) (∑ i, w i • put i) = _
  rw [antiB_sum]
  simp_rw [antiB_sum',antiB_smul,antiB_smul',antiB,mixed]
  simp [apply_ite _ _,Finset.sum_smul,dotProduct,smul_smul]

private lemma creators_anti (v w : n → ℂ) : antiB (creators v) (creators w) = 0 := by
  change antiB (∑ i, v i • put i) (∑ i, w i • put i) = _
  rw [antiB_sum]
  simp_rw [antiB_sum',antiB_smul,antiB_smul',antiB,put_put]
  simp

private lemma erasers_anti (v w : n → ℂ) : antiB (erasers v) (erasers w) = 0 := by
  change antiB (∑ i, v i • takeF i) (∑ i, w i • takeF i) = _
  rw [antiB_sum]
  simp_rw [antiB_sum',antiB_smul,antiB_smul',antiB,take_take]
  simp

def raw (J : Op n) : (n → ℂ) →ₗ[ℂ] FC n := creators.comp (toLin' J) - erasers

theorem raw_apply (J : Op n) (v : n → ℂ) : raw J v = creators (J *ᵥ v) - erasers v := rfl

omit [LinearOrder n] in
private lemma anti_left (A B C : FC n) :
    antiB (A-B) C = antiB A C - antiB B C := by
  unfold antiB
  rw [sub_mul,mul_sub]
  abel

omit [LinearOrder n] in
private lemma anti_right (A B C : FC n) :
    antiB C (A-B) = antiB C A - antiB C B := by
  unfold antiB
  rw [sub_mul,mul_sub]
  abel

theorem raw_anti {J : Op n} (hs : Jᵀ = -J) (v w : n → ℂ) :
    antiB (raw J v) (raw J w) = 0 := by
  rw [raw_apply,raw_apply,anti_left,anti_right,anti_right,
    creators_anti,erasers_anti,antiB_comm (erasers w),mixed_linear,mixed_linear]
  have e : w ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ w) := by
    rw [dotProduct_mulVec,← mulVec_transpose,hs,neg_mulVec,neg_dotProduct,dotProduct_comm]
  rw [e,neg_smul]
  abel

theorem raw_sq {J : Op n} (hs : Jᵀ = -J) (v : n → ℂ) : raw J v * raw J v = 0 := by
  ext i j
  exact add_self_eq_zero.mp (congrArg (fun a : FC n => a i j) (raw_anti hs v v))

/-- Every ordered polynomial, with repeated generators and arbitrary parity. -/
def rawSource (J : Op n) (hs : Jᵀ = -J) : Grass n →ₐ[ℂ] FC n :=
  ExteriorAlgebra.lift ℂ ⟨raw J,raw_sq hs⟩

theorem raw_vector {J : Op n} (hs : Jᵀ = -J) (v : n → ℂ) :
    rawSource J hs (ExteriorAlgebra.ι ℂ v) = raw J v :=
  ExteriorAlgebra.lift_ι_apply ℂ _ _ _

theorem raw_mixed {J : Op n} (hJ : Jᵀ * J = 1) (v w : n → ℂ) :
    antiB (erasers (J *ᵥ v)) (raw J w) = (v ⬝ᵥ w) • 1 := by
  rw [raw_apply,anti_right,mixed_linear,erasers_anti,sub_zero]
  rw [← vecMul_transpose J v,← dotProduct_mulVec,mulVec_mulVec,hJ,one_mulVec]

end
end Paper.Occupied
