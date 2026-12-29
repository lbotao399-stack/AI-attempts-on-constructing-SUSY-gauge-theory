import XuGap.ActualStationaryAPNativePath948
import XuGap.ActualStationaryNativeSignDefect948

/-! Original AP native spin transport is flat scalar cocycle on
the same gauge paths. Weighted sign-source defect and Hermiticity
therefore have exactly the old physical curvature cost. -/
noncomputable section
namespace XuGap.ActualStationaryAPNativeDefect948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativePhysicalSignWeightedDefect
open XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativePhysicalSignSize
open XuGap.ActualNativeBandSignHaar
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights XuGap.ActualMagneticSignedPaths
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift
open XuGap.ActualStationaryAPSpinCocycle948 XuGap.ActualStationaryAPNativePath948
open XuGap.ActualStationaryWeightedGramProduct948
variable {n:ℕ} [NeZero n]

omit [NeZero n] in
theorem apSign_real (ap:Fin 4→Bool) (x:Site n) (r:Index):
    star (apSign ap x r)=apSign ap x r:=by simp [apSign,star_zpow]

theorem apSign_reverse_star (ap:Fin 4→Bool) (x:Site n) (r:Index):
    star (apSign ap x r)=apSign ap (torusShift n x r) (-r):=by
  have h0:apSign ap x r≠0:=norm_ne_zero_iff.mp (by rw [apSign_norm];norm_num)
  apply mul_left_cancel₀ h0
  rw [apSign_reverse,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,apSign_norm]
  norm_num

theorem apU_star (ap:Fin 4→Bool) (U:Site n→Step → ColorMat)
    (h:∀ x a,star (colorLift (U x a):COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a))):
    ∀ x a,star (colorLift (apU ap U x a):COp)=colorLift (apU ap U (torusShift n x (stepVector a)) (opposite a)):=by
  intro x a
  have he (y:Site n) (s:Step):
      colorLift (apU ap U y s)=apSign ap y (stepVector s) • colorLift (U y s):=colorLiftLM.map_smul _ _
  have hs:stepVector (opposite a)=-stepVector a:=eq_neg_of_add_eq_zero_right (stepVector_opposite a)
  rw [he,he,star_smul,h,apSign_reverse_star,hs]

omit [NeZero n] in
theorem apU_real (ap:Fin 4→Bool) (U:Site n→Step → ColorMat)
    (h:∀ x a i j,star (U x a i j)=U x a i j):
    ∀ x a i j,star (apU ap U x a i j)=apU ap U x a i j:=by
  intro x a i j
  simp [apU,Matrix.smul_apply,smul_eq_mul,apSign_real,h]

def apSignSource (ap:Fin 4→Bool) (k:ℕ) (A:Config n):=
  actualSignMatrix n k (apU ap (nativeU A))

theorem ap_hermitian (ap:Fin 4→Bool) (k:ℕ) (A:Config n):
    (apSignSource ap k A).IsHermitian:=
  actualSignMatrix_hermitian n k _ (apU_norm ap _ (native_norm A)) (apU_star ap _ (native_star A))

theorem ap_weighted_defect (ap:Fin 4→Bool) (k:ℕ) (A:Config n) (δ:ℝ) (hδ:0≤δ) (h:loops A δ):
    bound (fullWeight n) (apSignSource ap k A*apSignSource ap k A-1) (loss δ):=by
  let U:=apU ap (nativeU A)
  let B:=physicalSignKernel n k U
  let E (x y:Site n):COp:=(∑ z,B x z*B z y)-(if x=y then 1 else 0)
  have hE:flatten E=apSignSource ap k A*apSignSource ap k A-1:=by
    unfold E B U apSignSource actualSignMatrix
    rw [flatten_sub,flatten_mul,flatten_one]
  have hc:∀ (x:Site n) (r s:Index),
    ‖physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s-
      physicalOrderTransport n U x (r+s)‖≤(2*δ)*(indexLength r+indexLength s)^2:=by
    intro x r s
    unfold U
    rw [ap_concat_norm]
    exact native_concat hδ h x r s
  have hh:=physicalSignKernel_defect_fromConcat n k U δ hδ (apU_norm ap _ (native_norm A)) hc
  have hR:=flatten_row E _ hh.1
  have hC:=flatten_col E _ hh.2
  have hEq:12*(8*δ*nativeMoment 2*nativeMoment 0)=loss δ:=by unfold loss;ring
  rw [hE,hEq] at hR hC
  exact ⟨hR,hC⟩

end XuGap.ActualStationaryAPNativeDefect948
end
#print axioms XuGap.ActualStationaryAPNativeDefect948.apSign_reverse_star
#print axioms XuGap.ActualStationaryAPNativeDefect948.apU_star
#print axioms XuGap.ActualStationaryAPNativeDefect948.apU_real
#print axioms XuGap.ActualStationaryAPNativeDefect948.ap_hermitian
#print axioms XuGap.ActualStationaryAPNativeDefect948.ap_weighted_defect
