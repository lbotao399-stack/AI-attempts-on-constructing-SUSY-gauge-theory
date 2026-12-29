import XuGap.ActualOriginalWindowGaugeCanonicalPair
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {a n:Type} [Fintype a] [Fintype n] [DecidableEq a] [DecidableEq n]
/-- Exact original stationary coarse Hessian value before adding the
coarse gauge-longitudinal term. The same original minimizer T
realizes the physical Kc; no separate normalization. -/
theorem actualWindowGaugeStationaryEnergy
    (Kf:Matrix a a ℝ) (Qr:Matrix n a ℝ)
    (α:ℝ) (T:Matrix a n ℝ) (Kc:Matrix n n ℝ)
    (hAT:(Kf+α • (Qr.transpose*Qr))*T=α • Qr.transpose)
    (hTA:T.transpose*(Kf+α • (Qr.transpose*Qr))=(α • Qr.transpose).transpose)
    (hKc:Kc=α • (1:Matrix n n ℝ)-T.transpose*(Kf+α • (Qr.transpose*Qr))*T)
    (B:n→ℝ):
    originalRealQuadratic944 Kc B=
      originalRealQuadratic944 Kf (T.mulVec B)+
        α*((B-Qr.mulVec (T.mulVec B)) ⬝ᵥ (B-Qr.mulVec (T.mulVec B))):=by
  let A:=Kf+α • (Qr.transpose*Qr)
  let X:=α • Qr.transpose
  let D:=α • (1:Matrix n n ℝ)
  let Q:=Matrix.fromBlocks A (-X) (-X.transpose) D
  let QD:=Matrix.fromBlocks A (0:Matrix a n ℝ) 0 Kc
  let W:=Matrix.fromBlocks (1:Matrix a a ℝ) T 0 (1:Matrix n n ℝ)
  let z:=Sum.elim (0:a→ℝ) B
  have he:W.transpose*Q*W=QD:=(actualWindowGaugeChartSquare A D Kc X T hAT hTA hKc).2
  have hW:W.toLin' z=Sum.elim (T.mulVec B) B:=by
    rw [Matrix.toLin'_apply]
    ext i; cases i <;> simp [W,z,Matrix.fromBlocks_mulVec,Function.comp_def]
  have hstar:star W=W.transpose:=Matrix.conjTranspose_eq_transpose_of_trivial W
  have hq:=originalRealQuadraticCongr944 Q W z
  rw [hstar,he,hW] at hq
  change originalRealQuadratic944 Q (Sum.elim (T.mulVec B) B)=originalRealQuadratic944 QD (Sum.elim (0:a→ℝ) B) at hq
  rw [actualWindowQuadraticBlockDiag] at hq
  simp only [originalRealQuadratic944,Matrix.mulVec_zero,star_zero,zero_dotProduct,zero_add] at hq
  have hQ:=actualWindowGaugeOriginalAction Kf Qr (0:Matrix n n ℝ) α (T.mulVec B) B
  simp only [Matrix.transpose_zero,Matrix.zero_mul,add_zero,Matrix.zero_mulVec,zero_dotProduct] at hQ
  change originalRealQuadratic944 Q (Sum.elim (T.mulVec B) B)=_ at hQ
  exact hq.symm.trans hQ
#print axioms actualWindowGaugeStationaryEnergy
end
end XuGap
