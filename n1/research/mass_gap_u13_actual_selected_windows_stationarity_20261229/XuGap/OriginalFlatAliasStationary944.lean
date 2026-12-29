import XuGap.OriginalFlatTransversePrecision944
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Literal (8.15) alias response, with the coarse and each fine
longitudinal subtraction and the actual physical counting scalar. -/
noncomputable section
namespace XuGap
open Matrix
open scoped Matrix BigOperators
variable {F S L:Type*} [Fintype F] [Fintype S] [Fintype L]
variable [DecidableEq F]

def originalFlatAliasColumn944 (cg:ℂ) (G f: L→Matrix F F ℂ)
    (q:L→Matrix F S ℂ) (E:L→ℂ) (K:Matrix F F ℂ)
    (Λ:Matrix S F ℂ) (l:L):Matrix F F ℂ :=
  cg • (G l*(f l)ᴴ*K) + E l • (q l*Λ)

theorem originalFlatAliasCoarse944 (cg κi:ℂ) (G f:L→Matrix F F ℂ)
    (q:L→Matrix F S ℂ) (E b:L→ℂ) (q0:Matrix F S ℂ)
    (G0 K:Matrix F F ℂ) (Λ:Matrix S F ℂ)
    (hf:∀ l,f l*q l=b l • q0)
    (hE:∑ l,b l*E l=1)
    (hG:cg • (∑ l,f l*G l*(f l)ᴴ)=G0-κi • (1:Matrix F F ℂ))
    (hK:G0*K=1-q0*Λ):
    (∑ l,f l*originalFlatAliasColumn944 cg G f q E K Λ l)=1-κi • K:=by
  have hterm (l:L):f l*originalFlatAliasColumn944 cg G f q E K Λ l=
      cg • ((f l*G l*(f l)ᴴ)*K)+(b l*E l) • (q0*Λ):=by
    unfold originalFlatAliasColumn944
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.mul_assoc]
    rw [hf l,Matrix.smul_mul,smul_smul,mul_comm (E l) (b l)]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib,←Finset.smul_sum,←Matrix.sum_mul,←Matrix.smul_mul,hG]
  rw [←Finset.sum_smul,hE,one_smul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,hK]
  abel

omit [Fintype L] in
theorem originalFlatAliasFine944 (cg:ℂ) (G f:L→Matrix F F ℂ)
    (q:L→Matrix F S ℂ) (E b:L→ℂ) (q0:Matrix F S ℂ)
    (K:Matrix F F ℂ) (Λ:Matrix S F ℂ)
    (Kf Gi:L→Matrix F F ℂ) (r:L→Matrix S S ℂ)
    (hf:∀ l,f l*q l=b l • q0)
    (hk:q0ᴴ*K=0) (hkill:∀ l,Kf l*q l=0)
    (hKG:∀ l,Kf l*G l=1-Gi l*q l*r l*(q l)ᴴ)
    (l:L):
    Kf l*originalFlatAliasColumn944 cg G f q E K Λ l=cg • ((f l)ᴴ*K):=by
  have hq:(q l)ᴴ*(f l)ᴴ=star (b l) • q0ᴴ:=by
    rw [←Matrix.conjTranspose_mul,hf,Matrix.conjTranspose_smul]
  have hh:(q l)ᴴ*(f l)ᴴ*K=0:=by rw [hq,Matrix.smul_mul,hk,smul_zero]
  unfold originalFlatAliasColumn944
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hKG,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]
  have hz:Gi l*q l*r l*(q l)ᴴ*(f l)ᴴ*K=0:=by
    rw [Matrix.mul_assoc (Gi l*q l*r l) (q l)ᴴ (f l)ᴴ,
      Matrix.mul_assoc (Gi l*q l*r l) ((q l)ᴴ*(f l)ᴴ) K,hh,Matrix.mul_zero]
  rw [hz,sub_zero,←Matrix.mul_assoc,hkill,Matrix.zero_mul,smul_zero,add_zero]

#print axioms originalFlatAliasCoarse944
#print axioms originalFlatAliasFine944
end XuGap
