import XuGap.NativePairLocalColorJ947
import XuGap.NativePairSiteAlgebra947
import Mathlib.Data.Matrix.Notation
namespace XuGap.NativePairSiteGram947
noncomputable section
set_option maxHeartbeats 1200000
open scoped Matrix InnerProductSpace BigOperators
open XuGap.NativePairTwoVectorBessel947 XuGap.NativePairSiteAlgebra947
open XuGap.MagneticSpin947
open XuGap.ActualNativeColorReality XuGap.ActualNativeQColor

def pairedSlots (u v:SC):Fin 4→SC:=![u,colorJ u,v,colorJ v]
def siteGram (u v:SC):Matrix (Fin 4) (Fin 4) ℂ:=fun i j=>⟪pairedSlots u v i,pairedSlots u v j⟫_ℂ

/-- Actual local Gram of the literal two spin/color site pairs.
The positive-partner J order is for trace only; changing each partner
to -J is a unitary diagonal basis change, preserving Pair trace. -/
theorem siteGram_form (u v:SC):
    siteGram u v =
      !![((‖u‖^2:ℝ):ℂ),0,⟪u,v⟫_ℂ,⟪u,colorJ v⟫_ℂ;
         0,((‖u‖^2:ℝ):ℂ),-star ⟪u,colorJ v⟫_ℂ,star ⟪u,v⟫_ℂ;
         star ⟪u,v⟫_ℂ,-⟪u,colorJ v⟫_ℂ,((‖v‖^2:ℝ):ℂ),0;
         star ⟪u,colorJ v⟫_ℂ,⟪u,v⟫_ℂ,0,((‖v‖^2:ℝ):ℂ)] :=by
  have hvu:⟪v,u⟫_ℂ=star ⟪u,v⟫_ℂ:=(inner_conj_symm v u).symm
  have hvJu:⟪v,colorJ u⟫_ℂ= -⟪u,colorJ v⟫_ℂ:=by
    calc
      _=star ⟪colorJ u,v⟫_ℂ:=(inner_conj_symm v (colorJ u)).symm
      _=_:=by rw [colorJ_cross,star_neg,star_star]
  have hJvu:⟪colorJ v,u⟫_ℂ=star ⟪u,colorJ v⟫_ℂ:=(inner_conj_symm (colorJ v) u).symm
  have hJvJu:⟪colorJ v,colorJ u⟫_ℂ=⟪u,v⟫_ℂ:=by rw [local_colorJ_inner,hvu,star_star]
  ext i j
  fin_cases i <;> fin_cases j
  · change ⟪u,u⟫_ℂ=((‖u‖^2:ℝ):ℂ)
    simp [inner_self_eq_norm_sq_to_K]
  · change ⟪u,colorJ u⟫_ℂ=0
    exact colorJ_self_orth u
  · rfl
  · rfl
  · change ⟪colorJ u,u⟫_ℂ=0
    exact inner_eq_zero_symm.mp (colorJ_self_orth u)
  · change ⟪colorJ u,colorJ u⟫_ℂ=((‖u‖^2:ℝ):ℂ)
    simp [inner_self_eq_norm_sq_to_K,colorJ_norm]
  · change ⟪colorJ u,v⟫_ℂ= -star ⟪u,colorJ v⟫_ℂ
    exact colorJ_cross u v
  · change ⟪colorJ u,colorJ v⟫_ℂ=star ⟪u,v⟫_ℂ
    exact local_colorJ_inner u v
  · change ⟪v,u⟫_ℂ=star ⟪u,v⟫_ℂ
    exact hvu
  · change ⟪v,colorJ u⟫_ℂ= -⟪u,colorJ v⟫_ℂ
    exact hvJu
  · change ⟪v,v⟫_ℂ=((‖v‖^2:ℝ):ℂ)
    simp [inner_self_eq_norm_sq_to_K]
  · change ⟪v,colorJ v⟫_ℂ=0
    exact colorJ_self_orth v
  · change ⟪colorJ v,u⟫_ℂ=star ⟪u,colorJ v⟫_ℂ
    exact hJvu
  · change ⟪colorJ v,colorJ u⟫_ℂ=⟪u,v⟫_ℂ
    exact hJvJu
  · change ⟪colorJ v,v⟫_ℂ=0
    exact inner_eq_zero_symm.mp (colorJ_self_orth v)
  · change ⟪colorJ v,colorJ v⟫_ℂ=((‖v‖^2:ℝ):ℂ)
    simp [inner_self_eq_norm_sq_to_K,colorJ_norm]

end
end XuGap.NativePairSiteGram947
#print axioms XuGap.NativePairSiteGram947.siteGram_form
