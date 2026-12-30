import OriginalActualFrameHessianPrice851
import OriginalActualRowColQuadratic851
import Mathlib.Tactic

/-! Original actual scaled mean-zero frame Hessian from its literal
two-endpoint pair error. Derive actual mean-zero projector identity,
row/col at most 2, and positive floor of the SAME projected Hessian;
no independent positive Hfr assumption. Fixed analytic per-pair
perturbation is supplied by the actual protected chart. -/
namespace XuGap.ActualFrameHessianPrice851
open ActualRowColQuadratic851 Matrix
open scoped BigOperators
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def meanP : Matrix (Slot I) (Slot I) ℝ:=meanZeroProjector

omit [Nonempty I] in theorem meanPSymmetric:(meanP (I:=I))ᵀ=meanP:=by
  ext u v
  unfold meanP meanZeroProjector
  simp only [Matrix.transpose_apply]
  by_cases h:u.2=v.2
  · rw [if_pos h,if_pos h.symm]
    by_cases he:u.1=v.1 <;> simp [he,eq_comm]
  · rw [if_neg h,if_neg (Ne.symm h)]

theorem meanPRow:rowCap (meanP (I:=I)) 2:=projectorRow

theorem meanPCol:colCap (meanP (I:=I)) 2:=by
  have h:rowCap ((meanP (I:=I))ᵀ) 2:=by rw [meanPSymmetric];exact meanPRow
  exact h

omit [Nonempty I] in theorem meanPAction (x:Slot I→ℝ)(u:Slot I):
    (meanP *ᵥ x) u=x u-(Fintype.card I:ℝ)⁻¹ * ∑ i:I,x (i,u.2):=by
  unfold Matrix.mulVec dotProduct meanP meanZeroProjector
  rw [Fintype.sum_prod_type]
  have hterm (i:I): (∑ k:Fin 3,(if u.2=k then (if u.1=i then 1 else 0)-(Fintype.card I:ℝ)⁻¹ else 0)*x (i,k))=
      ((if u.1=i then 1 else 0)-(Fintype.card I:ℝ)⁻¹)*x (i,u.2):=by
    simp_rw [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp_rw [hterm,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]

theorem meanPZeroSum (x:Slot I→ℝ)(k:Fin 3):∑ i:I,(meanP *ᵥ x) (i,k)=0:=by
  have hp:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  simp_rw [meanPAction,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  field_simp
  rw [Finset.card_univ];ring

omit [Nonempty I] in theorem meanPIdentity (x:Slot I→ℝ)(h:∀k,∑ i:I,x (i,k)=0):meanP *ᵥ x=x:=by
  funext u
  rw [meanPAction,h, mul_zero,sub_zero]

theorem meanPIdempotent:meanP (I:=I)*meanP=meanP:=by
  ext u v
  have h:(meanP *ᵥ (fun w=>meanP w v)) u=meanP u v:=by
    have hz:∀k,∑ i:I,meanP (i,k) v=0:=by
      intro k
      have hh:=meanPZeroSum (fun w:Slot I=>if w=v then 1 else 0) k
      have he (z:Slot I):(meanP *ᵥ (fun w:Slot I=>if w=v then 1 else 0)) z=meanP z v:=by
        unfold Matrix.mulVec dotProduct
        simp [mul_ite,Finset.sum_ite_eq']
      simpa only [he] using hh
    rw [meanPIdentity _ hz]
  exact h

def scaledPairErr (P:I→I→Slot I→Slot I→ℝ):Matrix (Slot I) (Slot I) ℝ:=
  (Fintype.card I:ℝ) • (pairError P:Matrix (Slot I) (Slot I) ℝ)

theorem scaledErrRow (P:I→I→Slot I→Slot I→ℝ)(C:ℝ)(hC:0≤C)
    (hrow:∀x y u,∑v:Slot I,|P x y u v|≤C)
    (hsupp:∀x y u v,u.1≠x→u.1≠y→P x y u v=0):
    rowCap (scaledPairErr P) (2*C):=by
  intro u
  let p:ℝ:=Fintype.card I
  have hp:0<p:=by dsimp [p];exact_mod_cast Fintype.card_pos
  change (∑ v:Slot I,|p*pairError P u v|)≤2*C
  simp_rw [abs_mul,abs_of_nonneg hp.le]
  rw [←Finset.mul_sum]
  calc
    _≤p*(2*C/p):=mul_le_mul_of_nonneg_left (pairErrorRow P C hC hrow hsupp u) hp.le
    _=_:=by field_simp

omit [Nonempty I] [DecidableEq I] in theorem scaledErrSymmetric (P:I→I→Slot I→Slot I→ℝ)
    (hsym:∀x y u v,P x y u v=P x y v u):
    (scaledPairErr P)ᵀ=scaledPairErr P:=by
  ext u v
  change (Fintype.card I:ℝ)*pairError P v u=(Fintype.card I:ℝ)*pairError P u v
  unfold pairError
  congr 2
  apply Finset.sum_congr rfl;intro x _
  apply Finset.sum_congr rfl;intro y _
  exact hsym x y v u

def projectedErr (P:I→I→Slot I→Slot I→ℝ):Matrix (Slot I) (Slot I) ℝ:=
  meanP*scaledPairErr P*meanP

theorem actualProjectedErrCaps (P:I→I→Slot I→Slot I→ℝ)(C:ℝ)(hc:0≤C)
    (hrow:∀x y u,∑v:Slot I,|P x y u v|≤C)
    (hsupp:∀x y u v,u.1≠x→u.1≠y→P x y u v=0)
    (hsym:∀x y u v,P x y u v=P x y v u):
    rowCap (projectedErr P) (8*C) ∧ colCap (projectedErr P) (8*C):=by
  have hR:=scaledErrRow P C hc hrow hsupp
  have hC:colCap (scaledPairErr P) (2*C):=by
    have h:rowCap ((scaledPairErr P)ᵀ) (2*C):=by rw [scaledErrSymmetric P hsym];exact hR
    exact h
  constructor
  · have h2:=actualAbsRowMul meanP (scaledPairErr P) 2 (2*C) (by norm_num) (by positivity) meanPRow hR
    have h3:=actualAbsRowMul (meanP*scaledPairErr P) meanP (2*(2*C)) 2 (by positivity) (by norm_num) h2 meanPRow
    unfold projectedErr
    convert h3 using 1
    ring
  · have h2:=actualAbsColMul meanP (scaledPairErr P) 2 (2*C) (by norm_num) (by positivity) meanPCol hC
    have h3:=actualAbsColMul (meanP*scaledPairErr P) meanP (2*(2*C)) 2 (by positivity) (by norm_num) h2 meanPCol
    unfold projectedErr
    convert h3 using 1
    ring

def actualFrameHessian (P:I→I→Slot I→Slot I→ℝ):Matrix (Slot I) (Slot I) ℝ:=
  2•(1:Matrix (Slot I) (Slot I) ℝ)+projectedErr P

theorem actualFrameHessianFloor (P:I→I→Slot I→Slot I→ℝ)(C:ℝ)(hc:0≤C)
    (hrow:∀x y u,∑v:Slot I,|P x y u v|≤C)
    (hsupp:∀x y u v,u.1≠x→u.1≠y→P x y u v=0)
    (hsym:∀x y u v,P x y u v=P x y v u):
    (actualFrameHessian P-(2-8*C)•(1:Matrix (Slot I) (Slot I) ℝ)).PosSemidef:=by
  obtain ⟨hr,hc0⟩:=actualProjectedErrCaps P C hc hrow hsupp hsym
  have hs:(projectedErr P).IsHermitian:=by
    unfold projectedErr Matrix.IsHermitian
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_mul,meanPSymmetric,scaledErrSymmetric P hsym]
    rw [mul_assoc]
  have hpos: (projectedErr P+(8*C)•(1:Matrix (Slot I) (Slot I) ℝ)).PosSemidef:=
    (actualSymmetricRowColBounds _ _ hs hr hc0).2
  convert hpos using 1
  unfold actualFrameHessian
  module

end
end XuGap.ActualFrameHessianPrice851
#print axioms XuGap.ActualFrameHessianPrice851.meanPAction
#print axioms XuGap.ActualFrameHessianPrice851.meanPIdempotent
#print axioms XuGap.ActualFrameHessianPrice851.actualProjectedErrCaps
#print axioms XuGap.ActualFrameHessianPrice851.actualFrameHessianFloor
