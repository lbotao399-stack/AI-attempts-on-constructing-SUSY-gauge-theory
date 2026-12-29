import XuGap.OriginalFlatAliasStationary944

/-! Literal (8.20) dual alias response on all coarse two-form coordinates.
The complement term is retained, not restricted to curvature range. -/
noncomputable section
namespace XuGap
open Matrix
open scoped Matrix BigOperators
variable {F C S U V:Type*} [Fintype F] [Fintype C] [Fintype S]
  [Fintype U] [Fintype V] [DecidableEq F] [DecidableEq V]

def originalFlatDualColumn944 (cg Y:ℂ) (H:Matrix U U ℂ)
    (d:Matrix U F ℂ) (G:Matrix F F ℂ) (f:Matrix C F ℂ)
    (d0:Matrix V C ℂ) (g:Matrix V U ℂ) (P:Matrix V V ℂ):
    Matrix U V ℂ:=
  cg • (H*d*G*fᴴ*d0ᴴ) + (cg*Y) • (gᴴ*(1-P))

theorem originalFlatDualAdjoint944 (cg Y:ℂ) (H:Matrix U U ℂ)
    (d:Matrix U F ℂ) (G:Matrix F F ℂ) (f:Matrix C F ℂ)
    (d0:Matrix V C ℂ) (g:Matrix V U ℂ) (P:Matrix V V ℂ)
    (K Gi:Matrix F F ℂ) (q:Matrix F S ℂ) (r:Matrix S S ℂ)
    (hK:dᴴ*H*d=K) (hG:K*G=1-Gi*q*r*qᴴ)
    (hf:dᴴ*gᴴ=fᴴ*d0ᴴ) (hP:d0ᴴ*(1-P)=0)
    (hq:qᴴ*fᴴ*d0ᴴ=0):
    dᴴ*originalFlatDualColumn944 cg Y H d G f d0 g P=cg • (fᴴ*d0ᴴ):=by
  unfold originalFlatDualColumn944
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]
  have hfirst:dᴴ*(H*d*G*fᴴ*d0ᴴ)=fᴴ*d0ᴴ:=by
    simp only [←Matrix.mul_assoc]
    rw [hK,hG,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]
    have hz:Gi*q*r*qᴴ*fᴴ*d0ᴴ=0:=by
      rw [Matrix.mul_assoc (Gi*q*r) qᴴ fᴴ,Matrix.mul_assoc (Gi*q*r) (qᴴ*fᴴ) d0ᴴ,hq,Matrix.mul_zero]
    rw [hz,sub_zero]
  have hsecond:dᴴ*(gᴴ*(1-P))=0:=by
    rw [←Matrix.mul_assoc,hf,Matrix.mul_assoc,hP,Matrix.mul_zero]
  rw [hfirst,hsecond,smul_zero,add_zero]

omit [DecidableEq F] in
theorem originalFlatDualResponse944 (cg Y:ℂ) (H:Matrix U U ℂ)
    (d:Matrix U F ℂ) (G:Matrix F F ℂ) (f:Matrix C F ℂ)
    (d0:Matrix V C ℂ) (g:Matrix V U ℂ) (P H0:Matrix V V ℂ)
    (K0:Matrix C C ℂ) (q:Matrix F S ℂ) (Λ:Matrix S C ℂ)
    (E:ℂ) (h0:d0ᴴ*H0*d0=K0)
    (hP:(1-P)*(H0*d0)=0) (hq:d*q=0):
    originalFlatDualColumn944 cg Y H d G f d0 g P*(H0*d0) =
      H*d*(cg • (G*fᴴ*K0)+E • (q*Λ)):=by
  unfold originalFlatDualColumn944
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc (gᴴ) (1-P),
    hP,Matrix.mul_zero,smul_zero,add_zero]
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,←Matrix.mul_assoc (H*d) q Λ,
    Matrix.mul_assoc H d q,hq,Matrix.mul_zero,Matrix.zero_mul,smul_zero,add_zero]
  congr 1
  simp only [Matrix.mul_assoc] at h0 ⊢
  rw [h0]

#print axioms originalFlatDualAdjoint944
#print axioms originalFlatDualResponse944
end XuGap
