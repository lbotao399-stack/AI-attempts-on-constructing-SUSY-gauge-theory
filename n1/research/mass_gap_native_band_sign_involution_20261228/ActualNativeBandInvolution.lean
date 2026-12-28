import XuGap.ActualNativeGamma5
import XuGap.NativeSmoothBandSpin947
import XuGap.NativeActualSmoothBand947
namespace XuGap.ActualNativeBandInvolution
noncomputable section
open scoped BigOperators InnerProductSpace
open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947
open XuGap.NativeSmoothBandSpin947 XuGap.NativeActualSmoothBand947
theorem gamma5_slash_anti (p:Fin 4→ℝ) (v:Spin):
    gamma5 (realSlash p v)=-(realSlash p (gamma5 v)):=by
  rw [realSlash_apply,realSlash_apply,map_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,gamma5_anti,smul_neg]

def signGraph (r:Fin 4→ℝ):Spin→L[ℂ]Spin:=
  ((2*graphEnergy r-1:ℝ):ℂ) • gamma5+
    (2*Complex.I*(graphEnergy r:ℂ)) • (gamma5.comp (realSlash r))

theorem signGraph_square (r:Fin 4→ℝ) (v:Spin):signGraph r (signGraph r v)=v:=by
  let a:ℂ:=((2*graphEnergy r-1:ℝ):ℂ)
  let b:ℂ:=2*Complex.I*(graphEnergy r:ℂ)
  have hx(w:Spin):signGraph r w=a • gamma5 w+b • gamma5 (realSlash r w):=rfl
  have h1:gamma5 (signGraph r v)=a • v+b • realSlash r v:=by
    rw [hx,map_add,map_smul,map_smul,gamma5_square,gamma5_square]
  have h2:gamma5 (realSlash r (signGraph r v))=-(a • realSlash r v)-b • ((realGraphSize r:ℂ) • v):=by
    rw [gamma5_slash_anti,h1,map_add,map_smul,map_smul,realSlash_square]
    change -(a • realSlash r v+b • ((realGraphSize r:ℂ) • v))=_
    abel
  change a • gamma5 (signGraph r v)+b • gamma5 (realSlash r (signGraph r v))=v
  rw [h1,h2,smul_add,smul_sub,smul_neg]
  simp only [smul_smul,←mul_assoc]
  
  have hc:(a*a-b*b*(realGraphSize r:ℂ))=1:=by
    have hD:1+realGraphSize r≠0:=by
      have hh:0≤realGraphSize r:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
      linarith
    have hDc:(1+(realGraphSize r:ℂ))≠0:=by exact_mod_cast hD
    unfold a b graphEnergy
    push_cast
    field_simp [hDc]
    ring_nf
    rw [Complex.I_sq]
    ring
  calc
    _=(a*a-b*b*(realGraphSize r:ℂ)) • v:=by
      have hs:a*b=b*a:=mul_comm _ _
      rw [hs]
      rw [sub_smul]
      abel
    _=v:=by rw [hc,one_smul]

-- Hermitian property follows from the literal real graph coefficients,
-- gamma5/slash Hermitian and anticommutator; no spectral sign model.
theorem signGraph_hermitian (r:Fin 4→ℝ) (v w:Spin):
    ⟪signGraph r v,w⟫_ℂ=⟪v,signGraph r w⟫_ℂ:=by
  unfold signGraph
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right]
  have hA:⟪gamma5 (realSlash r v),w⟫_ℂ=-⟪v,gamma5 (realSlash r w)⟫_ℂ:=by
    rw [gamma5_hermitian,realSlash_hermitian]
    have h:realSlash r (gamma5 w)=-(gamma5 (realSlash r w)):=by
      rw [gamma5_slash_anti,neg_neg]
    rw [h,inner_neg_right]
  rw [gamma5_hermitian,hA]
  simp only [map_sub,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  ring

def realBandSign (k:ℕ) (p:Fin 4→ℝ):Spin→L[ℂ]Spin:=
  gamma5*((2:ℂ) • smoothBandOperator k p-1)

theorem realBandSign_nonzero (k:ℕ) (p:Fin 4→ℝ) (hp:p≠0):
    realBandSign k p=signGraph (smoothBandWidth k p):=by
  unfold realBandSign smoothBandOperator signGraph graphOverlap
  rw [if_neg hp]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply,map_add,map_smul,map_sub]
  push_cast
  rw [smul_add,smul_smul,smul_smul,sub_smul,one_smul]
  simp only [mul_assoc]
  abel

theorem realBandSign_zero (k:ℕ):realBandSign k 0=-gamma5:=by
  unfold realBandSign smoothBandOperator
  rw [if_pos rfl]
  apply ContinuousLinearMap.ext
  intro v
  change gamma5 (((2:ℂ) • (0:Spin))-v)=-gamma5 v
  rw [smul_zero,zero_sub,map_neg]

theorem realBandSign_square (k:ℕ) (p:Fin 4→ℝ):
    realBandSign k p*realBandSign k p=1:=by
  by_cases hp:p=0
  · subst p
    rw [realBandSign_zero]
    apply ContinuousLinearMap.ext
    intro v
    change -gamma5 (-gamma5 v)=v
    rw [map_neg,neg_neg,gamma5_square]
  · rw [realBandSign_nonzero k p hp]
    apply ContinuousLinearMap.ext
    intro v
    change signGraph (smoothBandWidth k p) (signGraph (smoothBandWidth k p) v)=v
    exact signGraph_square _ _

theorem realBandSign_hermitian (k:ℕ) (p:Fin 4→ℝ) (v w:Spin):
    ⟪realBandSign k p v,w⟫_ℂ=⟪v,realBandSign k p w⟫_ℂ:=by
  by_cases hp:p=0
  · subst p
    simp only [realBandSign_zero,ContinuousLinearMap.neg_apply,inner_neg_left,inner_neg_right,gamma5_hermitian]
  · rw [realBandSign_nonzero k p hp]
    exact signGraph_hermitian _ _ _

end
end XuGap.ActualNativeBandInvolution
#print axioms XuGap.ActualNativeBandInvolution.gamma5_slash_anti
#print axioms XuGap.ActualNativeBandInvolution.signGraph_square
#print axioms XuGap.ActualNativeBandInvolution.signGraph_hermitian
#print axioms XuGap.ActualNativeBandInvolution.realBandSign_nonzero
#print axioms XuGap.ActualNativeBandInvolution.realBandSign_zero
#print axioms XuGap.ActualNativeBandInvolution.realBandSign_square
#print axioms XuGap.ActualNativeBandInvolution.realBandSign_hermitian
