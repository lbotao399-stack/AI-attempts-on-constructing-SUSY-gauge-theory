import XuGap.ActualOriginalWindowGaugeRootForm
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {m n r a:Type} [Fintype m] [Fintype n] [Fintype r] [Fintype a]
 [DecidableEq m] [DecidableEq n] [DecidableEq r]
omit [Fintype r] [Fintype a] [DecidableEq m] [DecidableEq n] [DecidableEq r] in
theorem actualWindowQuadraticBlockDiag (A:Matrix m m ℝ) (C:Matrix n n ℝ)
    (v:m→ℝ) (w:n→ℝ):
    originalRealQuadratic944 (Matrix.fromBlocks A (0:Matrix m n ℝ) 0 C) (Sum.elim v w)=
      originalRealQuadratic944 A v+originalRealQuadratic944 C w:=by
  simp [originalRealQuadratic944,Matrix.fromBlocks_mulVec,Function.comp_def,dotProduct,Fintype.sum_sum_type]
/-- Original Window (4) literal action identity on the actual
transverse/root coordinates. All gauge nullity and rooted-gradient
identities retained. The transformed physical cut chart comes from
that same original Hessian, not fitted precision. -/
theorem actualWindowGaugeRootAction
    (Kf:Matrix a a ℝ) (Qr:Matrix n a ℝ) (V:Matrix a m ℝ)
    (G:Matrix a r ℝ) (dc:Matrix n r ℝ)
    (hs:Kf.transpose=Kf) (hg:Kf*G=0) (hG:Qr*G=dc)
    (α:ℝ) (v:m→ℝ) (B:n→ℝ) (f:r→ℝ):
    let E:=actualWindowRootTransform (Qr*V) dc
    let K:=V.transpose*Kf*V
    let QD:=Matrix.fromBlocks K (0:Matrix m (n⊕r) ℝ) 0
      (Matrix.fromBlocks (α • (1:Matrix n n ℝ)) (0:Matrix n r ℝ) 0 (1:Matrix r r ℝ))
    let Q:=star E*QD*E
    let u:=V.mulVec v+G.mulVec f
    originalRealQuadratic944 Q (Sum.elim v (Sum.elim B f))=
      originalRealQuadratic944 Kf u+
        α*((B-Qr.mulVec u) ⬝ᵥ (B-Qr.mulVec u))+
        (dc.transpose.mulVec B ⬝ᵥ dc.transpose.mulVec B):=by
  dsimp only
  rw [←originalRealQuadraticCongr944,Matrix.toLin'_apply,actualWindowRootTransform_read]
  rw [actualWindowQuadraticBlockDiag,actualWindowQuadraticBlockDiag]
  rw [actualWindowFineQuadraticRoot Kf V G hs hg,actualWindowGaugeRootInnovation Qr V G dc hG]
  simp only [originalRealQuadratic944,star_trivial,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
  ring
#print axioms actualWindowQuadraticBlockDiag
#print axioms actualWindowGaugeRootAction
end
end XuGap
