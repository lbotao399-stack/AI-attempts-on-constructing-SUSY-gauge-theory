import XuGap.ActualNativeColorReality
import XuGap.NativePairTwoVectorBessel947
namespace XuGap.NativePairSiteGram947
noncomputable section
set_option maxHeartbeats 1200000
open scoped Matrix InnerProductSpace BigOperators
open XuGap.NativePairTwoVectorBessel947
open XuGap.MagneticSpin947
open XuGap.ActualNativeColorReality XuGap.ActualNativeQColor

theorem local_colorJ_inner (u v:SC):⟪colorJ u,colorJ v⟫_ℂ=star ⟪u,v⟫_ℂ:=by
  rw [PiLp.inner_apply,PiLp.inner_apply,star_sum]
  simp only [colorJ_apply,spinJ_inner]

theorem colorJ_self_orth (v:SC):⟪v,colorJ v⟫_ℂ=0:=by
  have h:=local_colorJ_inner v (colorJ v)
  have hs:star ⟪v,colorJ v⟫_ℂ=⟪colorJ v,v⟫_ℂ:=inner_conj_symm (colorJ v) v
  rw [colorJ_sq,inner_neg_right,hs] at h
  have h0:⟪colorJ v,v⟫_ℂ=0:=by linear_combination -h/2
  exact star_eq_zero.mp (hs.trans h0)

theorem colorJ_cross (u v:SC):⟪colorJ u,v⟫_ℂ= -star ⟪u,colorJ v⟫_ℂ:=by
  have h:=local_colorJ_inner u (colorJ v)
  rw [colorJ_sq,inner_neg_right] at h
  exact neg_eq_iff_eq_neg.mp h

def sitePairB (u v:SC):EuclideanSpace ℂ (Fin 2):=
  !₂[⟪u,v⟫_ℂ,⟪u,colorJ v⟫_ℂ]

theorem sitePairB_bessel (u v:SC):‖sitePairB u v‖^2≤‖u‖^2*‖v‖^2:=by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  change ‖⟪u,v⟫_ℂ‖^2+‖⟪u,colorJ v⟫_ℂ‖^2≤_
  exact two_vector_bessel u v (colorJ v) (colorJ_self_orth v) (colorJ_norm v)


end
end XuGap.NativePairSiteGram947
#print axioms XuGap.NativePairSiteGram947.local_colorJ_inner
#print axioms XuGap.NativePairSiteGram947.colorJ_self_orth
#print axioms XuGap.NativePairSiteGram947.colorJ_cross
#print axioms XuGap.NativePairSiteGram947.sitePairB_bessel
