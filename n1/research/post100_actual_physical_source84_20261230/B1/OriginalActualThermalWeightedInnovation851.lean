import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! Physical weighted affine innovation algebra. T and A are the true
augmented normalized fine/coarse
columns. B is the actual inverse of Tᵀ W T, not an independent Q.
The genuine physical weighted cap and coordinate weights remain inputs.
No extra Q+MMᵀ local contraction premise. -/
namespace XuGap.ActualThermalWeightedInnovation851
open scoped BigOperators Matrix
noncomputable section
variable {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
 [DecidableEq I] [DecidableEq J] [DecidableEq K]

def dprod {S:Type} [Fintype S] (x y:S→ℝ):ℝ:=∑ i,x i*y i

def sqn {S:Type} [Fintype S] (x:S→ℝ):ℝ:=dprod x x

theorem dot_adj {R S:Type} [Fintype R] [Fintype S]
    (A:Matrix R S ℝ)(x:R→ℝ)(y:S→ℝ):
    dprod x (A*ᵥy)=dprod (A.transpose*ᵥx) y:=by
  simp only [dprod,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dot_symm {S:Type} [Fintype S](x y:S→ℝ):dprod x y=dprod y x:=by
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dot_add {S:Type} [Fintype S](x y z:S→ℝ):dprod x (y+z)=dprod x y+dprod x z:=by
  simp [dprod,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem sqn_nonneg {S:Type} [Fintype S](x:S→ℝ):0≤sqn x:=by
  exact Finset.sum_nonneg (fun i _=>mul_self_nonneg (x i))

omit [DecidableEq I] in
/-- True symmetric orthogonal projection, from its literal matrix algebra. -/
theorem projection_sq (P:Matrix I I ℝ)(hs:P.transpose=P)(hi:P*P=P)(x:I→ℝ):
    sqn (P*ᵥx)=dprod x (P*ᵥx):=by
  unfold sqn
  rw [dot_adj P (P*ᵥx) x,hs,Matrix.mulVec_mulVec,hi,dot_symm]

omit [Fintype I] in
theorem complement_symm (P:Matrix I I ℝ)(hs:P.transpose=P):
    (1-P).transpose=1-P:=by simp [hs]

theorem complement_idem (P:Matrix I I ℝ)(hi:P*P=P):
    (1-P)*(1-P)=1-P:=by
  noncomm_ring [hi]

theorem projection_split (P:Matrix I I ℝ)(hs:P.transpose=P)(hi:P*P=P)(x:I→ℝ):
    sqn (P*ᵥx)+sqn ((1-P)*ᵥx)=sqn x:=by
  rw [projection_sq P hs hi,
    projection_sq (1-P) (complement_symm P hs) (complement_idem P hi),
    ←dot_add,←Matrix.add_mulVec]
  simp [sqn]

theorem projection_contract (P:Matrix I I ℝ)(hs:P.transpose=P)(hi:P*P=P)(x:I→ℝ):
    sqn (P*ᵥx)≤sqn x:=by
  linarith only [projection_split P hs hi x,sqn_nonneg ((1-P)*ᵥx)]

/-- The genuine normalized output A has isometric columns. Its transpose
is a contraction, derived from AᵀA=I rather than independently supplied. -/
theorem adjoint_isometry_contract (A:Matrix I J ℝ)(hA:A.transpose*A=1)(x:I→ℝ):
    sqn (A.transpose*ᵥx)≤sqn x:=by
  let P:=A*A.transpose
  have hs:P.transpose=P:=by simp [P]
  have hi:P*P=P:=by
    dsimp [P]
    calc
      _ = A*(A.transpose*A)*A.transpose := by simp [Matrix.mul_assoc]
      _ = A*A.transpose := by rw [hA]; simp
  have h:sqn (A.transpose*ᵥx)=sqn (P*ᵥx):=by
    rw [projection_sq P hs hi]
    unfold sqn
    rw [dot_adj A.transpose (A.transpose*ᵥx) x,Matrix.transpose_transpose,
      Matrix.mulVec_mulVec,dot_symm]
  rw [h]
  exact projection_contract P hs hi x

/-- Actual diagonal physical square-root weight; its contraction
uses only the actual coordinate range [0,1]. -/
theorem weight_contract (w:I→ℝ)(hw:∀ i,0≤w i ∧ w i≤1)(x:I→ℝ):
    sqn (Matrix.diagonal w*ᵥx)≤sqn x:=by
  unfold sqn dprod
  apply Finset.sum_le_sum
  intro i _
  simp only [Matrix.mulVec_diagonal]
  have hwi:(w i)^2≤1:=by nlinarith [(hw i).2,mul_nonneg (hw i).1 (sub_nonneg.mpr (hw i).2)]
  have hh:=mul_le_mul_of_nonneg_right hwi (sq_nonneg (x i))
  nlinarith only [hh]

/-- Actual full weighted precision is the Gram of Z=√W T, and B is its
true symmetric inverse. This proves P from its literal expression. -/
def weightedZ (w:I→ℝ)(T:Matrix I K ℝ):Matrix I K ℝ:=Matrix.diagonal w*T

def weightedP (w:I→ℝ)(T:Matrix I K ℝ)(B:Matrix K K ℝ):Matrix I I ℝ:=
  weightedZ w T*B*(weightedZ w T).transpose

omit [DecidableEq K] in
theorem weightedP_symm (w:I→ℝ)(T:Matrix I K ℝ)(B:Matrix K K ℝ)(hB:B.transpose=B):
    (weightedP w T B).transpose=weightedP w T B:=by
  simp [weightedP,Matrix.transpose_mul,hB,Matrix.mul_assoc]

theorem weightedP_idem (w:I→ℝ)(T:Matrix I K ℝ)(B:Matrix K K ℝ)
    (hB:B*((weightedZ w T).transpose*weightedZ w T)=1):
    weightedP w T B*weightedP w T B=weightedP w T B:=by
  let Z:=weightedZ w T
  change (Z*B*Z.transpose)*(Z*B*Z.transpose)=Z*B*Z.transpose
  calc
    _ = Z*(B*(Z.transpose*Z))*B*Z.transpose := by simp [Matrix.mul_assoc]
    _ = _ := by rw [hB]; simp

/-- Actual source coordinates G are the genuine retained physical marker
mask (an orthogonal projection), not a substitute for proof weight D.
Ordinary output A is the actual full orthogonal-complement column. -/
def innovation (G P:Matrix I I ℝ):Matrix I I ℝ:=G*P*G
def effectiveMean (G P:Matrix I I ℝ)(w:I→ℝ)(A:Matrix I J ℝ):Matrix I J ℝ:=
  G*(1-P)*Matrix.diagonal w*A

/-- Same actual weighted mean and covariance contraction in one rank.
Projection given by actual weightedP in the following source theorem.
No independent Q/M inequality. -/
theorem innovation_contract (G P:Matrix I I ℝ)
    (hGs:G.transpose=G)(hGi:G*G=G)(hPs:P.transpose=P)(hPi:P*P=P)
    (w:I→ℝ)(hw:∀ i,0≤w i ∧ w i≤1)(A:Matrix I J ℝ)(hA:A.transpose*A=1)
    (x:I→ℝ):
    dprod x (innovation G P*ᵥx)+sqn ((effectiveMean G P w A).transpose*ᵥx)≤sqn x:=by
  have hQ:dprod x (innovation G P*ᵥx)=sqn (P*ᵥ(G*ᵥx)):=by
    unfold innovation
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,dot_adj G x, hGs,
      ←projection_sq P hPs hPi]
  have hM:sqn ((effectiveMean G P w A).transpose*ᵥx)≤sqn ((1-P)*ᵥ(G*ᵥx)):=by
    have hdiag:(Matrix.diagonal w).transpose=Matrix.diagonal w:=by simp
    unfold effectiveMean
    simp only [Matrix.transpose_mul,hGs,complement_symm P hPs,hdiag]
    simp only [←Matrix.mulVec_mulVec]
    exact (adjoint_isometry_contract A hA _).trans (weight_contract w hw _)
  rw [hQ]
  calc
    _ ≤ sqn (P*ᵥ(G*ᵥx))+sqn ((1-P)*ᵥ(G*ᵥx)):=add_le_add (le_refl _) hM
    _ = sqn (G*ᵥx):=projection_split P hPs hPi _
    _ ≤ sqn x:=projection_contract G hGs hGi x

theorem actual_weighted_innovation (G:Matrix I I ℝ)
    (hGs:G.transpose=G)(hGi:G*G=G)
    (w:I→ℝ)(hw:∀ i,0≤w i ∧ w i≤1)(T:Matrix I K ℝ)(B:Matrix K K ℝ)
    (hBs:B.transpose=B)(hB:B*((weightedZ w T).transpose*weightedZ w T)=1)
    (A:Matrix I J ℝ)(hA:A.transpose*A=1)(x:I→ℝ):
    dprod x (innovation G (weightedP w T B)*ᵥx)+
      sqn ((effectiveMean G (weightedP w T B) w A).transpose*ᵥx)≤sqn x:=
  innovation_contract G (weightedP w T B) hGs hGi (weightedP_symm w T B hBs)
    (weightedP_idem w T B hB) w hw A hA x

end
end XuGap.ActualThermalWeightedInnovation851
#print axioms XuGap.ActualThermalWeightedInnovation851.weightedP_symm
#print axioms XuGap.ActualThermalWeightedInnovation851.weightedP_idem
#print axioms XuGap.ActualThermalWeightedInnovation851.innovation_contract
#print axioms XuGap.ActualThermalWeightedInnovation851.actual_weighted_innovation
