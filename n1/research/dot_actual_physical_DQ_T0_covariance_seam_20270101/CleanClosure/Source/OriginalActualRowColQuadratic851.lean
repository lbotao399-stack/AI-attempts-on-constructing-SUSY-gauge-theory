import OriginalActualPrincipalGramSpectral851
import Mathlib.Tactic

/-! Actual real coefficient row/column prices imply quadratic form
bounds without a volume factor; used on the TRUE covariance residual. -/
namespace XuGap.ActualRowColQuadratic851
open Matrix
open scoped BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]

def rowCap (A:Matrix I I ℝ)(K:ℝ):Prop:=∀ i,∑ j:I,|A i j|≤K
def colCap (A:Matrix I I ℝ)(K:ℝ):Prop:=∀ j,∑ i:I,|A i j|≤K

omit [DecidableEq I] in
theorem actualAbsRowMul (A B:Matrix I I ℝ)(K L:ℝ)(_hK:0≤K)(hL:0≤L)
    (hA:rowCap A K)(hB:rowCap B L):rowCap (A*B) (K*L):=by
  intro i
  calc
    _≤∑ j:I,∑ k:I,|A i k| *|B k j|:=by
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.mul_apply]
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun k=>A i k*B k j) Finset.univ
    _=∑ k:I,|A i k| *(∑ j:I,|B k j|):=by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _≤∑ k:I,|A i k| *L:=Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _))
    _=(∑ k:I,|A i k|)*L:=by rw [Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (hA i) hL

omit [DecidableEq I] in
theorem actualAbsColMul (A B:Matrix I I ℝ)(K L:ℝ)(hK:0≤K)(hL:0≤L)
    (hA:colCap A K)(hB:colCap B L):colCap (A*B) (K*L):=by
  have h:=actualAbsRowMul Bᵀ Aᵀ L K hL hK hB hA
  rw [←Matrix.transpose_mul] at h
  simpa only [colCap,rowCap,Matrix.transpose_apply,mul_comm L K] using h

omit [DecidableEq I] in
theorem actualSymRowCap (A:Matrix I I ℝ)(K:ℝ)(hr:rowCap A K)(hc:colCap A K):
    rowCap ((1/2:ℝ)•(A+Aᵀ)) K:=by
  intro i
  calc
    _≤∑ j:I,(1/2:ℝ)*(|A i j|+|A j i|):=by
      apply Finset.sum_le_sum
      intro j _
      simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.transpose_apply,abs_mul,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _=(1/2:ℝ)*((∑ j:I,|A i j|)+(∑ j:I,|A j i|)):=by rw [←Finset.mul_sum,Finset.sum_add_distrib]
    _≤K:=by linarith [hr i,hc i]

omit [DecidableEq I] in
theorem actualSymColCap (A:Matrix I I ℝ)(K:ℝ)(hr:rowCap A K)(hc:colCap A K):
    colCap ((1/2:ℝ)•(A+Aᵀ)) K:=by
  intro j
  have h:=actualSymRowCap A K hr hc j
  simpa only [Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,add_comm] using h

omit [DecidableEq I] in
theorem actualQuadraticAbs (D:Matrix I I ℝ)(K:ℝ)(hr:rowCap D K)(hc:colCap D K)(x:I→ℝ):
    |x ⬝ᵥ (D *ᵥ x)|≤K*(∑ i:I,(x i)^2):=by
  unfold dotProduct Matrix.mulVec
  simp_rw [dotProduct,Finset.mul_sum]
  calc
    _≤∑ i:I,∑ j:I,|x i*(D i j*x j)|:=by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum (fun i _=>Finset.abs_sum_le_sum_abs _ _)
    _≤∑ i:I,∑ j:I,|D i j| *((x i)^2+(x j)^2)/2:=by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [abs_mul]
      have h:2*|x i| *|x j|≤(x i)^2+(x j)^2:=by
        nlinarith only [sq_nonneg (|x i|-|x j|),sq_abs (x i),sq_abs (x j)]
      nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (D i j))]
    _=(1/2:ℝ)*((∑ i:I,(∑ j:I,|D i j|)*(x i)^2)+(∑ j:I,(∑ i:I,|D i j|)*(x j)^2)):=by
      have h1:(∑ i:I,∑ j:I,|D i j| *(x i)^2)=∑ i:I,(∑ j:I,|D i j|)*(x i)^2:=by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
      have h2:(∑ i:I,∑ j:I,|D i j| *(x j)^2)=∑ j:I,(∑ i:I,|D i j|)*(x j)^2:=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
      calc
        _=((∑ i:I,∑ j:I,|D i j| *(x i)^2)+(∑ i:I,∑ j:I,|D i j| *(x j)^2))/2:=by
          simp_rw [mul_add,add_div,Finset.sum_add_distrib,←Finset.sum_div]
        _=_:=by rw [h1,h2]; ring
    _≤K*(∑ i:I,(x i)^2):=by
      have h1:(∑ i:I,(∑ j:I,|D i j|)*(x i)^2)≤∑ i:I,K*(x i)^2:=
        Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _))
      have h2:(∑ j:I,(∑ i:I,|D i j|)*(x j)^2)≤∑ j:I,K*(x j)^2:=
        Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _))
      rw [←Finset.mul_sum] at h1 h2
      linarith
    _=_:=by rw [Finset.mul_sum]

theorem actualSymmetricRowColBounds (D:Matrix I I ℝ)(K:ℝ)(hD:D.IsHermitian)
    (hr:rowCap D K)(hc:colCap D K):
    (K•(1:Matrix I I ℝ)-D).PosSemidef ∧ (D+K•(1:Matrix I I ℝ)).PosSemidef:=by
  have hId:(K•(1:Matrix I I ℝ)).IsHermitian:=Matrix.isHermitian_one.smul (show IsSelfAdjoint K from rfl)
  have hF:∀ x:I→ℝ,|star x ⬝ᵥ (D *ᵥ x)|≤K*(∑ i:I,(x i)^2):=by
    intro x
    simpa only [star_trivial] using actualQuadraticAbs D K hr hc x
  constructor
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hId.sub hD,fun x=>?_⟩
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul]
    have he:star x ⬝ᵥ x=∑ i:I,(x i)^2:=by simp [dotProduct,pow_two]
    rw [he]
    simp only [smul_eq_mul]
    exact sub_nonneg.mpr ((le_abs_self _).trans (hF x))
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hD.add hId,fun x=>?_⟩
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_add,dotProduct_smul]
    have he:star x ⬝ᵥ x=∑ i:I,(x i)^2:=by simp [dotProduct,pow_two]
    rw [he]
    simp only [smul_eq_mul]
    linarith only [neg_abs_le (star x ⬝ᵥ (D *ᵥ x)),hF x]

end
end XuGap.ActualRowColQuadratic851
#print axioms XuGap.ActualRowColQuadratic851.actualAbsRowMul
#print axioms XuGap.ActualRowColQuadratic851.actualAbsColMul
#print axioms XuGap.ActualRowColQuadratic851.actualSymRowCap
#print axioms XuGap.ActualRowColQuadratic851.actualSymColCap
#print axioms XuGap.ActualRowColQuadratic851.actualQuadraticAbs
#print axioms XuGap.ActualRowColQuadratic851.actualSymmetricRowColBounds
