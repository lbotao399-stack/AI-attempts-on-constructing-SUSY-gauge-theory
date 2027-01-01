import OriginalActualSixPhysicalRows851

/-! Literal primary (8.33),(8.34),(10.13) flat mismatch cancellation.
The actual dual identities and positive metric are consumed before
absolute row/path pricing. This is not an isometry assumption on
truncated or transported physical M. -/
namespace XuGap.ActualFlatMismatchSource851
open scoped Matrix BigOperators
open Matrix
noncomputable section
variable {I J F C P Q R:Type} [Fintype I] [Fintype J] [Fintype F] [Fintype C]
 [Fintype P] [Fintype Q] [Fintype R] [DecidableEq I]
variable (Hinv:Matrix I I ℝ)(Jf:Matrix F I ℝ)(Jc:Matrix C J ℝ)(T:Matrix I J ℝ)
 (df:Matrix I P ℝ)(dc:Matrix J Q ℝ)(Q1:Matrix Q P ℝ)(d0:Matrix Q R ℝ)(ψ:Matrix R P ℝ)(k:ℝ)

def Mf : Matrix F C ℝ:=Jf*Hinv*T*Jcᵀ
def Mn : Matrix Q C ℝ:=k⁻¹ • (dcᵀ*Jcᵀ)

omit [Fintype C] [Fintype P] in
theorem fineDualExact (hGram:Hinvᵀ*(Jfᵀ*Jf)=1)
    (hdual:Tᵀ*df=dc*Q1):
    (Mf Hinv Jf Jc T)ᵀ*(Jf*df)=Jc*dc*Q1:=by
  unfold Mf
  simp only [transpose_mul,transpose_transpose]
  calc
    _ = Jc*(Tᵀ*(Hinvᵀ*(Jfᵀ*Jf))*df):=by simp only [Matrix.mul_assoc]
    _ = _:=by rw [hGram,Matrix.mul_one,hdual,Matrix.mul_assoc]

omit [Fintype C] [Fintype Q] in
theorem noiseDualExact (hk:k≠0):
    k • (Mn Jc dc k)ᵀ=Jc*dc:=by
  unfold Mn
  simp only [transpose_smul,transpose_mul,transpose_transpose,smul_smul,mul_inv_cancel₀ hk,one_smul]

omit [Fintype C] in
/-- Actual Qr = Q1 + d0' ψ. Both physically related fine and coarse
linear coordinates cancel, including a tree gradient; arbitrary A,B
may be extended from their genuine common inner patch. -/
theorem actualFlatMismatch (hGram:Hinvᵀ*(Jfᵀ*Jf)=1)
    (hdual:Tᵀ*df=dc*Q1)(hgrad:dc*d0=0)(hk:k≠0)
    (a:P→ℝ)(b:Q→ℝ):
    (Mf Hinv Jf Jc T)ᵀ *ᵥ ((Jf*df)*ᵥ a) +
    (Mn Jc dc k)ᵀ *ᵥ (k • (b-(Q1+d0*ψ)*ᵥ a)) -
    (Jc*dc)*ᵥ b = 0:=by
  have hf:=fineDualExact Hinv Jf Jc T df dc Q1 hGram hdual
  have hn:=noiseDualExact Jc dc k hk
  rw [mulVec_mulVec,hf,mulVec_smul,←smul_mulVec,hn,mulVec_sub,add_mulVec,mulVec_add]
  rw [mulVec_mulVec,mulVec_mulVec]
  have hzero:(Jc*dc)*(d0*ψ)=0:=by
    calc
      _=Jc*((dc*d0)*ψ):=by simp only [Matrix.mul_assoc]
      _=0:=by simp [hgrad]
  rw [hzero,zero_mulVec]
  simp

end
end XuGap.ActualFlatMismatchSource851
#print axioms XuGap.ActualFlatMismatchSource851.fineDualExact
#print axioms XuGap.ActualFlatMismatchSource851.noiseDualExact
#print axioms XuGap.ActualFlatMismatchSource851.actualFlatMismatch
