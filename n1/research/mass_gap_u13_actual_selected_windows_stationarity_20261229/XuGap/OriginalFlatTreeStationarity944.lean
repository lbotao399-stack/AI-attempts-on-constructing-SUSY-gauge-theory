import XuGap.OriginalFlatTransversePrecision944

/-! The literal tree-slice correction (November (8.35)–(8.36)).
The root value of phi is from the same actual selected tree path
correction, not a fitted shift. Coarse/fine counting adjoints use the
same physical counting scalar in both the stationary identities. -/
noncomputable section
namespace XuGap
open Matrix
open scoped Matrix BigOperators
variable {F C V W U:Type*} [Fintype F] [Fintype C] [Fintype V] [Fintype W]

def originalFlatTreeColumn944 (A0:Matrix F C ℂ) (d:Matrix F V ℂ)
    (φ:Matrix V C ℂ):Matrix F C ℂ:=A0+d*φ

omit [Fintype C] in
theorem originalFlatTreeCoarse944 (A0:Matrix F C ℂ) (d:Matrix F V ℂ)
    (φ:Matrix V C ℂ) (Q Qr:Matrix C F ℂ) (d0:Matrix C W ℂ)
    (ψ:Matrix W F ℂ) (root:Matrix W V ℂ)
    (hQ:Qr=Q+d0*ψ) (hroot:Qr*d=d0*root)
    (hφ:root*φ= -(ψ*A0)):
    Qr*originalFlatTreeColumn944 A0 d φ=Q*A0:=by
  unfold originalFlatTreeColumn944
  rw [Matrix.mul_add,←Matrix.mul_assoc,hroot,Matrix.mul_assoc,hφ,hQ,
    Matrix.add_mul,Matrix.mul_neg,Matrix.mul_assoc,add_neg_cancel_right]

omit [Fintype W] [Fintype C] in
theorem originalFlatTreeCurvature944 (A0:Matrix F C ℂ) (d:Matrix F V ℂ)
    (φ:Matrix V C ℂ) (D:Matrix U F ℂ) (hd:D*d=0):
    D*originalFlatTreeColumn944 A0 d φ=D*A0:=by
  unfold originalFlatTreeColumn944
  rw [Matrix.mul_add,←Matrix.mul_assoc,hd,Matrix.zero_mul,add_zero]

theorem originalFlatTreePrecision944 (A0:Matrix F C ℂ) (d:Matrix F V ℂ)
    (φ:Matrix V C ℂ) (Q Qr:Matrix C F ℂ) (d0:Matrix C W ℂ)
    (ψ:Matrix W F ℂ) (K:Matrix F F ℂ) (K0:Matrix C C ℂ) (c:ℂ)
    (hQ:Qr=Q+d0*ψ) (hd:K*d=0)
    (h0:d0ᴴ*K0=0) (hK:K*A0=c • (Qᴴ*K0)):
    K*originalFlatTreeColumn944 A0 d φ=c • (Qrᴴ*K0):=by
  rw [originalFlatTreeCurvature944 A0 d φ K hd,hK,hQ,Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul,Matrix.add_mul,Matrix.mul_assoc,h0,Matrix.mul_zero,add_zero]

#print axioms originalFlatTreeCoarse944
#print axioms originalFlatTreeCurvature944
#print axioms originalFlatTreePrecision944
end XuGap
