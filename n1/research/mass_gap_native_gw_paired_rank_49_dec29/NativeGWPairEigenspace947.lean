import Mathlib
namespace XuGap.NativeGWPairEigenspace947
noncomputable section
variable {P Q:Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]

def eig (A:P→ₗ[ℂ]P) (lam:ℂ):Submodule ℂ P:=LinearMap.ker (A-lam • LinearMap.id)

theorem eig_mem (A:P→ₗ[ℂ]P) (lam:ℂ) (u:P):
    u∈eig A lam↔A u=lam • u:=by
  unfold eig
  rw [LinearMap.mem_ker]
  change A u-lam • u=0↔_
  exact sub_eq_zero

/-- Exact nonzero/nonunit eigenvalue pairing for the two diagonal
blocks of D_F D_F*. This uses the actual block idempotent equations,
not an assumption that lattice chirality paired rank is automatic. -/
def pairEquiv (A:P→ₗ[ℂ]P) (B:Q→ₗ[ℂ]P) (C:P→ₗ[ℂ]Q) (D:Q→ₗ[ℂ]Q)
    (hBC:∀ u,B (C u)=A u-A (A u))
    (hCB:∀ v,C (B v)=D v-D (D v))
    (hCA:∀ u,C (A u)=C u-D (C u))
    (hAB:∀ v,A (B v)=B v-B (D v))
    (lam:ℂ) (h0:lam≠0) (h1:lam≠1):
    eig A lam ≃ₗ[ℂ]eig (LinearMap.id-D) lam where
  toFun:=fun u=>⟨C u.1,by
    apply (eig_mem (LinearMap.id-D) lam _).mpr
    have hu: A u.1=lam • u.1:=(eig_mem A lam _).mp u.2
    change C u.1-D (C u.1)=lam • C u.1
    rw [←hCA,hu,map_smul]⟩
  invFun:=fun v=>⟨(lam*(1-lam))⁻¹ • B v.1,by
    apply (eig_mem A lam _).mpr
    have hv: v.1-D v.1=lam • v.1:=(eig_mem (LinearMap.id-D) lam _).mp v.2
    rw [map_smul,hAB,←map_sub,hv,map_smul,smul_comm]⟩
  left_inv:=by
    intro u
    apply Subtype.ext
    have hu: A u.1=lam • u.1:=(eig_mem A lam _).mp u.2
    change (lam*(1-lam))⁻¹ • B (C u.1)=u.1
    rw [hBC,hu,map_smul,hu,smul_smul,←sub_smul]
    rw [show lam-lam*lam=lam*(1-lam) by ring,smul_smul,inv_mul_cancel₀ (mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm h1))),one_smul]
  right_inv:=by
    intro v
    apply Subtype.ext
    have hv: v.1-D v.1=lam • v.1:=(eig_mem (LinearMap.id-D) lam _).mp v.2
    have hv':D v.1=(1-lam) • v.1:=by
      calc
        _=v.1-(v.1-D v.1):=by abel
        _=_:=by rw [hv,sub_smul,one_smul]
    change C ((lam*(1-lam))⁻¹ • B v.1)=v.1
    rw [map_smul,hCB,hv',map_smul,hv',smul_smul,←sub_smul]
    rw [show (1-lam)-(1-lam)*(1-lam)=lam*(1-lam) by ring,
      smul_smul,inv_mul_cancel₀ (mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm h1))),one_smul]
  map_add':=by intro u v; apply Subtype.ext; exact map_add C _ _
  map_smul':=by intro c u; apply Subtype.ext; exact map_smul C _ _

end
end XuGap.NativeGWPairEigenspace947
#print axioms XuGap.NativeGWPairEigenspace947.eig_mem
#print axioms XuGap.NativeGWPairEigenspace947.pairEquiv
