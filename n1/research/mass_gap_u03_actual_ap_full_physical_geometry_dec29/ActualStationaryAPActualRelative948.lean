import XuGap.ActualStationaryAPSpinCocycle948
import XuGap.ActualStationaryAntiperiodicLift948

/-! Same actual AP cocycle and physical shortest lift: divide by
the actual shortest path phase. Endpoint reflection cut phases
then cancel. A nonidentity normalized character needs a true
different winding, so the original rooted exponential tail pays. -/
noncomputable section
namespace XuGap.ActualStationaryAPActualRelative948
open scoped BigOperators
open XuGap.MagneticGrid
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryAPSpinCocycle948
open XuGap.ActualStationaryAntiperiodicLift948 XuGap.ActualStationaryReflectedEndpoint948
open XuGap.ActualStationaryReflectedBandWidth948
local notation "PSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {n:ℕ} [NeZero n]

def normalizedAP (ap:Fin 4→Bool) (x:PSite n) (r s:Index):ℂ:=
  (apSign ap (neutralSite n x) (turnA s))⁻¹*apSign ap (neutralSite n x) (turnA r)

theorem normalizedAP_same (ap:Fin 4→Bool) (x:PSite n) (r:Index):normalizedAP ap x r r=1:=by
  unfold normalizedAP
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [apSign_norm];norm_num))

theorem normalizedAP_norm (ap:Fin 4→Bool) (x:PSite n) (r s:Index):‖normalizedAP ap x r s‖=1:=by
  simp [normalizedAP,norm_mul,norm_inv,apSign_norm]

theorem actual_open_phase_error (ap:Fin 4→Bool) (x:PSite n) (r s:Index)
    (he:physicalEndpoint x r=physicalEndpoint x s) (hs:indexNatLength s≤ indexNatLength r)
    (a b R:ℝ) (hab:b<a) (hR:(indexNatLength r:ℝ)≤R) (c:ℂ):
    ‖c*(normalizedAP ap x r s-1)‖*Real.exp (b*R)≤
      2*Real.exp (-(a-b)*(n:ℝ)/2)*(‖c‖*Real.exp (a*R)) := by
  by_cases h:normalizedAP ap x r s=1
  · simp [h]
    positivity
  have hne:r≠s:=by intro e; subst s;exact h (normalizedAP_same ap x r)
  have hn:((n:ℝ)/2)≤R:=by
    have hlen:=physical_open_mismatch x r s he hne hs
    have hcast:(n:ℝ)≤2*(indexNatLength r:ℝ):=by exact_mod_cast hlen
    linarith
  have hp:‖normalizedAP ap x r s-1‖≤2:=by
    have h:=norm_sub_le (normalizedAP ap x r s) (1:ℂ)
    rwa [normalizedAP_norm,norm_one,one_add_one_eq_two] at h
  rw [norm_mul]
  calc
    _≤‖c‖*2*Real.exp (b*R):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (Real.exp_nonneg _)
    _≤2*Real.exp (-(a-b)*(n:ℝ)/2)*(‖c‖*Real.exp (a*R)):=by
      rw [show 2*Real.exp (-(a-b)*(n:ℝ)/2)*(‖c‖*Real.exp (a*R))=
        ‖c‖*2*Real.exp (-(a-b)*(n:ℝ)/2+a*R) by rw [Real.exp_add]; ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hn)]

end XuGap.ActualStationaryAPActualRelative948
end
#print axioms XuGap.ActualStationaryAPActualRelative948.normalizedAP_same
#print axioms XuGap.ActualStationaryAPActualRelative948.normalizedAP_norm
#print axioms XuGap.ActualStationaryAPActualRelative948.actual_open_phase_error
