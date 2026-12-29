import XuGap.ActualOriginalWindowGaugeRootIntegral
namespace XuGap
noncomputable section
open Matrix
open scoped BigOperators Matrix
variable {m n r a:Type} [Fintype m] [Fintype n] [Fintype r] [Fintype a]
/-- Gauge nullity of the original fine Hessian eliminates both cross
and longitudinal terms in its actual transverse/root decomposition.
V and G are the literal transverse/root coordinate maps. -/
theorem actualWindowFineQuadraticRoot (Kf:Matrix a a ℝ) (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (hs:Kf.transpose=Kf) (hg:Kf*G=0) (v:m→ℝ) (f:r→ℝ):
    originalRealQuadratic944 Kf (V.mulVec v+G.mulVec f)=
      originalRealQuadratic944 (V.transpose*Kf*V) v:=by
  have hg':G.transpose*Kf=0:=by
    have he:=congrArg Matrix.transpose hg
    simpa only [Matrix.transpose_mul,hs,Matrix.transpose_zero] using he
  simp only [originalRealQuadratic944,star_trivial,Matrix.mulVec_add,Matrix.mulVec_mulVec,hg,
    Matrix.zero_mulVec,add_zero,add_dotProduct]
  have hzero: (G *ᵥ f) ⬝ᵥ (Kf*V) *ᵥ v=0:=by
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,←Matrix.mul_assoc,hg',Matrix.zero_mul,Matrix.vecMul_zero,zero_dotProduct]
  rw [hzero,add_zero]
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,←Matrix.mul_assoc,←Matrix.dotProduct_mulVec]
omit [Fintype n] in
/-- The original rooted predictor identity Qr G=dc (same physical
root values) yields the literal second chart coarse innovation. -/
theorem actualWindowGaugeRootInnovation (Qr:Matrix n a ℝ) (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (dc:Matrix n r ℝ) (hG:Qr*G=dc) (v:m→ℝ) (B:n→ℝ) (f:r→ℝ):
    B-Qr.mulVec (V.mulVec v+G.mulVec f)=B-(Qr*V).mulVec v-dc.mulVec f:=by
  simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,hG]
  abel
omit [Fintype n] in
/-- The literal fine curl has no dependence on the actual root
coordinate f; d1 G=0 is the original exact curl-gradient relation. -/
theorem actualWindowGaugeRootCurl (d1:Matrix n a ℝ) (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (hG:d1*G=0) (v:m→ℝ) (f:r→ℝ):
    d1.mulVec (V.mulVec v+G.mulVec f)=(d1*V).mulVec v:=by
  simp [Matrix.mulVec_add,Matrix.mulVec_mulVec,hG]
#print axioms actualWindowFineQuadraticRoot
#print axioms actualWindowGaugeRootInnovation
#print axioms actualWindowGaugeRootCurl
end
end XuGap
