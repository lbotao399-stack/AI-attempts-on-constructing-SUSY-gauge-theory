import XuGap.OriginalMarkedGaussianChange944
import XuGap.OriginalMarkedGaussianPhysical944
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix MeasureTheory
open scoped Matrix BigOperators
variable {a i n r o:Type} [Fintype a] [Fintype i] [Fintype n] [Fintype r] [Fintype o] [DecidableEq i]
/-- Literal conditional fine Gaussian at FIXED original coarse field B,
as in Short distance (14c). No integration of B and no replacement
of the original full law by a window marginal. -/
def originalShortTagWeight851 (Kf:Matrix a a ℝ)(Qr:Matrix n a ℝ)(J:Matrix a i ℝ)
    (B:n→ℝ)(α:ℝ)(x:i→ℝ):ℝ:=
  Real.exp (-(originalRealQuadratic944 Kf (J.mulVec x)+α*((B-Qr.mulVec (J.mulVec x))⬝ᵥ(B-Qr.mulVec (J.mulVec x))))/2)
/-- Same actual fine field after the rooted zero-at-physical-root gauge
change from one complete forest slice to the other. G L is the same
literal gradient correction built along the new tree path. -/
theorem originalShortTagFixedCoarse851 (Kf:Matrix a a ℝ)(Qr:Matrix n a ℝ)
    (J J':Matrix a i ℝ)(G:Matrix a r ℝ)(L:Matrix r i ℝ)(M:Matrix i i ℝ)
    (hJ:J'*M=J+G*L)(hs:Kf.transpose=Kf)(hK:Kf*G=0)(hQ:Qr*G=0)
    (B:n→ℝ)(α:ℝ)(x:i→ℝ):
    originalShortTagWeight851 Kf Qr J' B α (M.toLin' x)=originalShortTagWeight851 Kf Qr J B α x:=by
  have hz:J'.mulVec (M.toLin' x)=J.mulVec x+G.mulVec (L.mulVec x):=by
    rw [Matrix.toLin'_apply,Matrix.mulVec_mulVec,hJ,Matrix.add_mulVec,←Matrix.mulVec_mulVec]
  have hq:Qr.mulVec (J.mulVec x+G.mulVec (L.mulVec x))=Qr.mulVec (J.mulVec x):=by
    simp [Matrix.mulVec_add,Matrix.mulVec_mulVec,←Matrix.mul_assoc,hQ]
  have hg':G.transpose*Kf=0:=by
    have he:=congrArg Matrix.transpose hK
    simpa only [Matrix.transpose_mul,hs,Matrix.transpose_zero] using he
  have hk':originalRealQuadratic944 Kf (J.mulVec x+G.mulVec (L.mulVec x))=originalRealQuadratic944 Kf (J.mulVec x):=by
    simp only [originalRealQuadratic944,star_trivial,Matrix.mulVec_add,Matrix.mulVec_mulVec,hK,
      Matrix.zero_mulVec,add_zero,add_dotProduct,←Matrix.mul_assoc,Matrix.zero_mul]
    have hzero: (G *ᵥ (L *ᵥ x)) ⬝ᵥ (Kf*J) *ᵥ x=0:=by
      rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,←Matrix.mul_assoc,hg',Matrix.zero_mul,Matrix.vecMul_zero,zero_dotProduct]
    rw [show (G*L) *ᵥ x ⬝ᵥ (Kf*J) *ᵥ x=0 by simpa only [Matrix.mulVec_mulVec] using hzero,add_zero]
  simp only [originalShortTagWeight851,hz,hq,hk']
omit [Fintype n] [Fintype o] in
theorem originalShortTagFixedCurl851 (d1:Matrix o a ℝ)
    (J J':Matrix a i ℝ)(G:Matrix a r ℝ)(L:Matrix r i ℝ)(M:Matrix i i ℝ)
    (hJ:J'*M=J+G*L)(hD:d1*G=0)(x:i→ℝ):
    d1.mulVec (J'.mulVec (M.toLin' x))=d1.mulVec (J.mulVec x):=by
  have hz:J'.mulVec (M.toLin' x)=J.mulVec x+G.mulVec (L.mulVec x):=by
    rw [Matrix.toLin'_apply,Matrix.mulVec_mulVec,hJ,Matrix.add_mulVec,←Matrix.mulVec_mulVec]
  rw [hz]
  simp [Matrix.mulVec_add,Matrix.mulVec_mulVec,←Matrix.mul_assoc,hD]
#print axioms originalShortTagFixedCoarse851
#print axioms originalShortTagFixedCurl851
end
end XuGap.NativeSchwartz
