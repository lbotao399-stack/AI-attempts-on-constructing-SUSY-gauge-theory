import XuGap.ActualOriginalWindowGaussianLinearCovariance
import XuGap.ActualOriginalWindowGaugeInverse
import XuGap.ActualOriginalWindowGaugeCurl
namespace XuGap
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix
variable {m n p:Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- Literal fine physical curl row of the actual folded fine/coarse
Gaussian precision. It ignores the coarse variable in original, not
whitened, coordinates. -/
def actualWindowFineCurl (d1:Matrix p m ℝ):Matrix p (m⊕n) ℝ:=
  fun i j=>Sum.elim (d1 i) (fun _=>0) j
omit [DecidableEq m] [DecidableEq n] in
theorem actualWindowFineCurlBlock (d1:Matrix p m ℝ)
    (K:Matrix m m ℝ) (L:Matrix m n ℝ) (M:Matrix n m ℝ) (N:Matrix n n ℝ):
    actualWindowFineCurl (n:=n) d1 * Matrix.fromBlocks K L M N *
       (actualWindowFineCurl (n:=n) d1).transpose=d1*K*d1.transpose:=by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type]
  simp [actualWindowFineCurl,Matrix.fromBlocks]
/-- The actual normalized Gaussian curl integral equals the literal
fine fluctuation plus transported coarse curl covariance. The actual
rooted/quotient finite precision positive definite is still the
named original WindowStep cut input; no fitted moments or whitening
matrix are assumed. -/
theorem actualWindowGaugeCurlIntegral
    (d1:Matrix p m ℝ) (A Ai:Matrix m m ℝ) (D C Ci:Matrix n n ℝ)
    (X T:Matrix m n ℝ)
    (hAT:A*T=X) (hTA:T.transpose*A=X.transpose)
    (hC:C=D-T.transpose*A*T) (hAi:A*Ai=1) (hCi:C*Ci=1)
    (hQ:(Matrix.fromBlocks A (-X) (-X.transpose) D).PosDef)
    (i j:p):
    let Q:=Matrix.fromBlocks A (-X) (-X.transpose) D
    let B:=actualWindowFineCurl (n:=n) d1
    (∫ x:(m⊕n)→ℝ,(B.mulVec x i)*(B.mulVec x j)*
      Real.exp (-originalRealQuadratic944 Q x/2))/
      (∫ x:(m⊕n)→ℝ,Real.exp (-originalRealQuadratic944 Q x/2))=
      ((d1*T)*Ci*(d1*T).transpose+d1*Ai*d1.transpose) i j:=by
  dsimp
  let Q:=Matrix.fromBlocks A (-X) (-X.transpose) D
  let V:=Matrix.fromBlocks (Ai+T*Ci*T.transpose) (T*Ci) (Ci*T.transpose) Ci
  have hQV:Q*V=1:=actualWindowGaugeInverse A Ai D C Ci X T hAT hTA hC hAi hCi
  obtain ⟨M,hM⟩:=originalWhitenMatrix944 Q hQ
  have hdet:M.det≠0:=by
    intro hz
    have h:=congrArg Matrix.det hM
    simp [Matrix.det_mul,hz] at h
  rw [actualWindowGaussianLinearCovariance Q V M hQV hdet hM]
  dsimp [V]
  rw [actualWindowFineCurlBlock,actualWindowGaugeCurlPair]
  rfl
#print axioms actualWindowFineCurlBlock
#print axioms actualWindowGaugeCurlIntegral
end
end XuGap
