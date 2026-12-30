import Paper.Split

/-! # Adding an isotropic column in the Grassmann integral

The first skew form can be singular. A three-shear change of variables
preserves both the exponent and the orientation. -/
namespace Paper.Split
open Matrix
noncomputable section
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma balanced (M W : Matrix n n ℂ) (a : Wᵀ*M= -(M*W)) (b : W*W*W=0) :
    let T := 1+W+(1/2:ℂ) • (W*W)
    Tᵀ*M*T=M := by
  intro T
  have k : (W*W)ᵀ*M=M*(W*W) := by
    rw [transpose_mul,mul_assoc,a,mul_neg,← mul_assoc,a,neg_mul,neg_neg,mul_assoc]
  have t : Tᵀ*M=M*(1-W+(1/2:ℂ) • (W*W)) := by
    unfold T
    rw [transpose_add,transpose_add,transpose_one,transpose_smul,add_mul,add_mul,one_mul,
      smul_mul_assoc,a,k,mul_add,mul_sub,mul_one,mul_smul_comm,sub_eq_add_neg]
  rw [t,mul_assoc]
  have g : (1-W+(1/2:ℂ) • (W*W))*T=1 := by
    have z : W*(W*W)=0 := by rw [← mul_assoc,b]
    have l : W*W*(W*W)=0 := by rw [← mul_assoc,b,zero_mul]
    unfold T
    simp only [mul_add,add_mul,sub_mul,one_mul,mul_one,mul_smul_comm,smul_mul_assoc,
      b,z,l,smul_zero]
    module
  rw [g,mul_one]

variable (U : Matrix n m ℂ) (V : Matrix m n ℂ)

/-- The linear map used by the substitution. -/
def bridge : Matrix (n ⊕ m) (n ⊕ m) ℂ :=
  fromBlocks 1 U V (1+(1/2:ℂ) • (V*U))

theorem bridge_det (zero : U*V=0) : (bridge U V).det=1 := by
  let Z := (1/2:ℂ) • V
  have z : Z+Z=V := by unfold Z; module
  have u : U*Z=0 := by rw [show Z=(1/2:ℂ) • V from rfl,Matrix.mul_smul,zero,smul_zero]
  let P := fromBlocks (1 : Matrix n n ℂ) 0 Z (1 : Matrix m m ℂ)
  let Q := fromBlocks (1 : Matrix n n ℂ) U 0 (1 : Matrix m m ℂ)
  have g : P*(Q*P)=bridge U V := by
    unfold P Q bridge
    rw [fromBlocks_multiply,fromBlocks_multiply]
    simp only [u,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,add_zero,zero_add,z]
    rw [add_comm (Z*U),show Z*U=(1/2:ℂ) • (V*U) by rw [← Matrix.smul_mul]]
  rw [← g,det_mul,det_mul]
  simp [P,Q]

theorem bridge_form (A : Matrix n n ℂ) (J : Matrix m m ℂ)
    (zero : U*V=0) (a : Aᵀ= -A) (j : Jᵀ= -J) (k : J*V= -(Uᵀ*A)) :
    (bridge U V)ᵀ*fromBlocks A 0 0 J*bridge U V=fromBlocks A 0 0 J := by
  let W := fromBlocks (0 : Matrix n n ℂ) U V (0 : Matrix m m ℂ)
  have y : Vᵀ*J= -(A*U) := by
    have e := congrArg Matrix.transpose k
    rw [transpose_mul,j,transpose_neg,transpose_mul,a,transpose_transpose,
      Matrix.mul_neg,Matrix.neg_mul,neg_neg] at e
    exact neg_eq_iff_eq_neg.mp e
  have p : Wᵀ*fromBlocks A 0 0 J= -(fromBlocks A 0 0 J*W) := by
    unfold W
    rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_neg]
    simp only [transpose_zero,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,neg_zero,y,k,neg_neg]
  have q : W*W=fromBlocks (0 : Matrix n n ℂ) 0 0 (V*U) := by
    unfold W
    rw [fromBlocks_multiply]
    simp only [zero,Matrix.mul_zero,Matrix.zero_mul,add_zero]
  have r : W*W*W=0 := by
    rw [q]
    unfold W
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,Matrix.mul_assoc,zero,fromBlocks_zero]
  have h : bridge U V=1+W+(1/2:ℂ) • (W*W) := by
    rw [q,← fromBlocks_one]
    unfold W bridge
    rw [fromBlocks_add,fromBlocks_smul,fromBlocks_add]
    simp
  rw [h]
  exact balanced _ _ p r

/-- The observable may be an arbitrary ordered polynomial. -/
theorem add_null {l : Type} [Fintype l] [DecidableEq l] (A : Matrix n n ℂ) (J : Matrix m m ℂ)
    (zero : U*V=0) (a : Aᵀ= -A) (j : Jᵀ= -J) (k : J*V= -(Uᵀ*A))
    (Q : Matrix l n ℂ) (O : Grass l) :
    berezinOn (gaussianOn (fromBlocks A 0 0 J)*subst (fromCols Q (Q*U)) O) =
      berezinOn (gaussianOn (fromBlocks A 0 0 J)*subst (fromCols Q (0 : Matrix l m ℂ)) O) := by
  have g := berezin_change (bridge_form U V A J zero a j k) (bridge_det U V zero)
    (subst (fromCols Q (0 : Matrix l m ℂ)) O)
  rw [subst_comp,bridge] at g
  erw [fromCols_mul_fromBlocks] at g
  simpa only [Matrix.mul_one,Matrix.zero_mul,add_zero] using g

end
end Paper.Split
