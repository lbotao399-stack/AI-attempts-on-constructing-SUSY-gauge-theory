import XuGap.ActualOriginalWindowGaugePhysicalBridge
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {a m n r p:Type} [Fintype a] [Fintype m] [Fintype n] [Fintype r]
 [DecidableEq a] [DecidableEq m] [DecidableEq n] [DecidableEq r]
/-- Original Window(2)–(4) literal physical curl pair on the same
finite folded cut. The Schur fine/coarse covariance equals the
transverse direct covariance through exact normalized true Gaussian
integration and the actual original root chart. Both coercivity and
root chart geometry are the named original cut source, no covariance
or chart equivalence assumed separately. -/
theorem actualWindowGaugeExactPair
    (e:(a⊕n)≃m⊕(n⊕r))
    (Kf:Matrix a a ℝ) (Qr:Matrix n a ℝ) (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (dc:Matrix n r ℝ) (Li:Matrix r r ℝ)
    (hLi:Li*(dc.transpose*dc)=1)
    (hVG:Function.Injective (fun z:(m→ℝ)×(r→ℝ)=>V.mulVec z.1+G.mulVec z.2))
    (hs:Kf.transpose=Kf) (hg:Kf*G=0) (hG:Qr*G=dc)
    (Ki:Matrix m m ℝ) (hK:(V.transpose*Kf*V).PosDef)
    (hKi:(V.transpose*Kf*V)*Ki=1)
    (d1:Matrix p a ℝ) (hd1:d1*G=0)
    (α:ℝ) (hα:0<α)
    (A Ai:Matrix a a ℝ) (D C Ci:Matrix n n ℝ) (X T:Matrix a n ℝ)
    (hA:A=Kf+α • (Qr.transpose*Qr)) (hD:D=α • (1:Matrix n n ℝ)+dc*dc.transpose)
    (hX:X=α • Qr.transpose)
    (hAT:A*T=X) (hTA:T.transpose*A=X.transpose)
    (hC:C=D-T.transpose*A*T) (hAi:A*Ai=1) (hCi:C*Ci=1)
    (hAp:A.PosDef) (hCp:C.PosDef) (i j:p):
    ((d1*T)*Ci*(d1*T).transpose+d1*Ai*d1.transpose) i j=
      ((d1*V)*Ki*(d1*V).transpose) i j:=by
  subst A
  subst D
  subst X
  have hLeft:=actualWindowGaugeFinal d1 _ Ai _ C Ci _ T hAT hTA hC hAi hCi hAp hCp i j
  have hBridge:=actualWindowGaugePhysicalBridge e Kf Qr V G dc hVG d1 α i j
  have hRight:=actualWindowGaugeRootPhysical Kf Qr V G dc Li hLi hs hg hG Ki hK hKi d1 hd1 α hα i j
  exact hLeft.symm.trans (hBridge.trans hRight)
#print axioms actualWindowGaugeExactPair
end
end XuGap
