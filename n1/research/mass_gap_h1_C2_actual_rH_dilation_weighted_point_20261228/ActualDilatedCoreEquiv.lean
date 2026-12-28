import XuGap.ActualDilatedSmooth
import XuGap.RealCutoff
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)
 (r:ℝ) (hr:0<r)
def actualDilatedCoreEquiv:S.resolution.smooth≃ₗ[ℂ](actualDilatedSpectrum S r hr).resolution.smooth where
  toFun v:=⟨v,actualSmooth_scaledCut S (actualDilatedSpectrum S r hr) r hr (actualDilatedSpectrum_cut S r hr) v⟩
  invFun w:=⟨w,(actualSmooth_scaledCut_iff S (actualDilatedSpectrum S r hr) r hr (actualDilatedSpectrum_cut S r hr) w).mp w.property⟩
  left_inv:=fun _v=>Subtype.ext rfl
  right_inv:=fun _v=>Subtype.ext rfl
  map_add':=fun _v _w=>Subtype.ext rfl
  map_smul':=fun _c _v=>Subtype.ext rfl
theorem actualDilatedCoreEquiv_value (v:S.resolution.smooth):
    (actualDilatedCoreEquiv S r hr v:H)=(v:H):=rfl
theorem actualDilatedCoreEquiv_inv_value (v:(actualDilatedSpectrum S r hr).resolution.smooth):
    ((actualDilatedCoreEquiv S r hr).symm v:H)=(v:H):=rfl
theorem actualDilatedCoreEquiv_inv_p (m:ℕ) (v:(actualDilatedSpectrum S r hr).resolution.smooth):
    S.resolution.pieces.p m ((actualDilatedCoreEquiv S r hr).symm v)≤
      2*(1+r⁻¹)^m*(actualDilatedSpectrum S r hr).resolution.pieces.p (2+m) v:=by
  have hCut (e:ℝ):S.cut e=(actualDilatedSpectrum S r hr).cut (e/r⁻¹):=by
    rw [actualDilatedSpectrum_cut S r hr,div_inv_eq_mul,show e*r/r=e by field_simp]
  exact actualSmooth_scaledCut_p_le (actualDilatedSpectrum S r hr) S r⁻¹ (inv_pos.mpr hr) hCut v m
#print axioms XuGap.actualDilatedCoreEquiv
#print axioms XuGap.actualDilatedCoreEquiv_value
#print axioms XuGap.actualDilatedCoreEquiv_inv_value
#print axioms XuGap.actualDilatedCoreEquiv_inv_p
end XuGap
