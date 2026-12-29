import Mathlib

/-! Exact positive scalar estimates for the real cell Fourier
coefficient envelope in original Curvature §2 (2), §3 (5).
The four cover directions, and L^4 local offsets, are distinct. -/
noncomputable section
namespace XuGap.ActualStationaryFreeGramScale948
open scoped BigOperators

theorem exp_tail_lower (a:ℝ) (ha:0<a):
    a/(1+a)≤1-Real.exp (-a) := by
  have hp:0<1+a:=by linarith
  have hE:1+a≤Real.exp a:=by linarith [Real.add_one_le_exp a]
  have hInv:Real.exp (-a)≤(1+a)⁻¹:=by
    rw [Real.exp_neg]
    exact inv_le_inv₀ (Real.exp_pos a) hp |>.mpr hE
  calc
    a/(1+a)=1-(1+a)⁻¹:=by field_simp
    _≤1-Real.exp (-a):=sub_le_sub_left hInv _

theorem signed_geometric_bound (a:ℝ) (ha:0<a):
    (1+Real.exp (-a))/(1-Real.exp (-a))≤2*(1+a)/a := by
  have hden:0<1-Real.exp (-a):=by
    have h:=Real.exp_lt_one_iff.mpr (show -a<0 by linarith)
    linarith
  have hN:1+Real.exp (-a)≤2:=by linarith
  have hD:=exp_tail_lower a ha
  apply (div_le_iff₀ hden).mpr
  have h:=mul_le_mul_of_nonneg_left hD (show 0≤2*(1+a)/a by positivity)
  have hEq:2*(1+a)/a*(a/(1+a))=2:=by field_simp
  rw [hEq] at h
  linarith

theorem four_dimensional_bound (b L:ℝ) (hb:0<b) (hL:1≤L):
    ((1+Real.exp (-(b/L^2)))/(1-Real.exp (-(b/L^2))))^4
      ≤(2*(1+b)/b)^4*L^8 := by
  have hLp:0<L:=by linarith
  have h:=signed_geometric_bound (b/L^2) (by positivity)
  have hEq:2*(1+b/L^2)/(b/L^2)=2*(L^2+b)/b:=by field_simp
  rw [hEq] at h
  have hB:2*(L^2+b)/b≤(2*(1+b)/b)*L^2:=by
    have hLs:1≤L^2:=by nlinarith
    apply (div_le_iff₀ hb).mpr
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hb.ne']
    nlinarith [mul_le_mul_of_nonneg_left hLs hb.le]
  have hNon:0≤(1+Real.exp (-(b/L^2)))/(1-Real.exp (-(b/L^2))):=by
    apply div_nonneg (by positivity)
    have ht:=Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hb (pow_pos hLp 2)))
    linarith
  calc
    _≤((2*(1+b)/b)*L^2)^4:=pow_le_pow_left₀ hNon (h.trans hB) 4
    _=_:=by ring

end XuGap.ActualStationaryFreeGramScale948
end
#print axioms XuGap.ActualStationaryFreeGramScale948.exp_tail_lower
#print axioms XuGap.ActualStationaryFreeGramScale948.signed_geometric_bound
#print axioms XuGap.ActualStationaryFreeGramScale948.four_dimensional_bound
