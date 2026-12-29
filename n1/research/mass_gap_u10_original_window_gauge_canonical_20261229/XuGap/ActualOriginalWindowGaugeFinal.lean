import XuGap.ActualOriginalWindowGaugeCurlIntegral
import XuGap.ActualOriginalWindowGaugePositive
namespace XuGap
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix
variable {m n p:Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- Original Window (2)(3) actual normalized curl pair from the
literal original fine/coarse cut data. Positivity of the joint
Hessian, actual inverse and Gaussian whitening are derived, not
extra assumptions. The two cut coercivities and Schur identities
are original source inputs. -/
theorem actualWindowGaugeFinal
    (d1:Matrix p m ℝ) (A Ai:Matrix m m ℝ) (D C Ci:Matrix n n ℝ)
    (X T:Matrix m n ℝ)
    (hAT:A*T=X) (hTA:T.transpose*A=X.transpose)
    (hC:C=D-T.transpose*A*T) (hAi:A*Ai=1) (hCi:C*Ci=1)
    (hA:A.PosDef) (hCp:C.PosDef) (i j:p):
    let Q:=Matrix.fromBlocks A (-X) (-X.transpose) D
    let B:=actualWindowFineCurl (n:=n) d1
    (∫ x:(m⊕n)→ℝ,(B.mulVec x i)*(B.mulVec x j)*
      Real.exp (-originalRealQuadratic944 Q x/2))/
      (∫ x:(m⊕n)→ℝ,Real.exp (-originalRealQuadratic944 Q x/2))=
      ((d1*T)*Ci*(d1*T).transpose+d1*Ai*d1.transpose) i j:=
  actualWindowGaugeCurlIntegral d1 A Ai D C Ci X T hAT hTA hC hAi hCi
    (actualWindowGaugeJointPositive A D C X T hAT hTA hC hA hCp) i j
#print axioms actualWindowGaugeFinal
end
end XuGap
