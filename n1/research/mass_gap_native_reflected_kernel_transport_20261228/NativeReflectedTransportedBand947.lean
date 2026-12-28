import XuGap.NativeReflectedBandOperator947
import XuGap.NativeReflectedGrid947
import XuGap.ActualNativeSpinColorLift
import XuGap.ActualNativeColorNorm
namespace XuGap.NativeReflectedTransportedBand947
noncomputable section
open scoped BigOperators Matrix
open XuGap.MagneticSpin947 XuGap.NativeDonorSpinBridge947 XuGap.NativeReflectedDirac947
open XuGap.NativeReflectedBandVector947 XuGap.NativeReflectedBandOperator947
open XuGap.NativeReflectedGrid947 XuGap.ActualNativeSpinColorLift XuGap.ActualNativeColorNorm
open XuGap.ActualNativeBandKernel XuGap.ActualNativeBandOperatorMoments
open XuGap.ActualNativeBandHaar XuGap.ActualNativeHaarWeights

abbrev SC:=SpinColor Spin
abbrev Mat3:=Matrix (Fin 3) (Fin 3) ℂ

def SColor:SC→L[ℂ]SC:=spinLift SCLM

theorem SColor_norm (v:SC):‖SColor v‖=‖v‖:=by
  have hn(u:Spin):‖reflectSpin u‖^2=‖u‖^2:=by
    have h:=congrArg Complex.re (reflectSpin_inner u u)
    rw [@norm_sq_eq_re_inner ℂ,@norm_sq_eq_re_inner ℂ]
    exact h
  have h:‖SColor v‖^2=‖v‖^2:=by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    rw [SColor,spinLift_apply]
    exact hn (v i)
  nlinarith [norm_nonneg (SColor v),norm_nonneg v]

theorem KColor_reflect (k:ℕ) (r:Index):
    spinLift (KOp k (reflAlias r))*SColor=SColor*spinLift (KOp k r):=by
  unfold SColor
  rw [←spinLift_mul,←spinLift_mul,KOp_reflect]

theorem KColor_reflected_value (k:ℕ) (r:Index) (v:SC):
    spinLift (KOp k (reflAlias r)) (SColor v)=SColor (spinLift (KOp k r) v):=
  congrArg (fun A:SC→L[ℂ]SC=>A v) (KColor_reflect k r)

theorem SColor_color_commute (B:Mat3) (v:SC):
    colorLift B (SColor v)=SColor (colorLift B v):=by
  have h:spinLift SCLM*colorLift B=colorLift B*spinLift SCLM:=spin_color_commute SCLM B
  exact congrArg (fun A:SC→L[ℂ]SC=>A v) h.symm

def rIndexEquiv:Index≃Index where
  toFun:=reflAlias
  invFun:=reflAlias
  left_inv:=reflAlias_involution
  right_inv:=reflAlias_involution

def reflectedField {n:ℕ} (v:Grid n→SC) (x:Grid n):SC:=SColor (v (rGrid x))

theorem reflectedField_mass {n:ℕ} [NeZero n] (v:Grid n→SC):
    (∑ x:Grid n,‖reflectedField v x‖^2)=∑ x:Grid n,‖v x‖^2:=by
  unfold reflectedField
  simp_rw [SColor_norm]
  exact reflected_grid_mass n v

def nativeTransportedRow {n:ℕ} (k:ℕ) (U:Index→Grid n→Mat3) (v:Grid n→SC) (x:Grid n) (r:Index):SC:=
  spinLift (KOp k r) (colorLift (U r x) (v (x+reduce r)))

def nativeTransportedApply {n:ℕ} (k:ℕ) (U:Index→Grid n→Mat3) (v:Grid n→SC) (x:Grid n):SC:=
  ∑' r:Index,nativeTransportedRow k U v x r

def liftedKernel (k:ℕ) (r:Index):SC→L[ℂ]SC:=spinLift (KOp k r)

theorem liftedKernel_norm (k:ℕ) (r:Index):‖liftedKernel k r‖≤‖KOp k r‖:=spinLift_norm _

theorem bounded_native_spin_row_summable (k:ℕ) (F:Index→SC) (C:ℝ) (_hC:0≤C)
    (hF:∀ r,‖F r‖≤C):Summable (fun r:Index=>liftedKernel k r (F r)):=by
  have hh(r:Index):‖liftedKernel k r (F r)‖≤‖KOp k r‖*C:=
    ((liftedKernel k r).le_opNorm _).trans (mul_le_mul (liftedKernel_norm k r) (hF r) (norm_nonneg _) (norm_nonneg _))
  exact Summable.of_norm (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hh ((KOp_summable k).mul_right C))

theorem nativeTransportedRow_summable {n:ℕ} [NeZero n] (k:ℕ) (U:Index→Grid n→Mat3)
    (hU:∀ r x,‖(colorLift (U r x):SC→L[ℂ]SC)‖≤1)
    (v:Grid n→SC) (x:Grid n):Summable (nativeTransportedRow k U v x):=by
  let F:Index→SC:=fun r=>colorLift (U r x) (v (x+reduce r))
  let C:ℝ:=∑ y:Grid n,‖v y‖
  have hC:0≤C:=Finset.sum_nonneg (fun y _=>norm_nonneg (v y))
  have hv(y:Grid n):‖v y‖≤C:=Finset.single_le_sum (fun y _=>norm_nonneg (v y)) (Finset.mem_univ y)
  have hF(r:Index):‖F r‖≤C:=by
    let B:SC→L[ℂ]SC:=colorLift (U r x)
    change ‖B (v (x+reduce r))‖≤C
    have hB:‖B‖≤1:=hU r x
    calc
      _≤‖B‖*‖v (x+reduce r)‖:=B.le_opNorm _
      _≤1*C:=mul_le_mul hB (hv _) (norm_nonneg _) (by norm_num)
      _=_:=one_mul _
  exact bounded_native_spin_row_summable k F C hC hF

/-- The complete periodized original transported Band acts compatibly
with exact finite site reflection and physical spin Pin lift. The
color average is the same native signed path average (whose literal
frame and complete word relation are supplied separately). Assumption
hUR states the exact reflection of that actual matrix, not an
approximation or replacement of the physical regulator. -/
theorem nativeTransported_reflection {n:ℕ} [NeZero n] (k:ℕ)
    (U UR:Index→Grid n→Mat3)
    (hUR:∀ r x,UR r x=U (reflAlias r) (rGrid x))
    (hU:∀ r x,‖(colorLift (U r x):SC→L[ℂ]SC)‖≤1)
    (v:Grid n→SC) (x:Grid n):
    nativeTransportedApply k UR (reflectedField v) x=
      SColor (nativeTransportedApply k U v (rGrid x)):=by
  have hr(r:Index):nativeTransportedRow k UR (reflectedField v) x r=
      SColor (nativeTransportedRow k U v (rGrid x) (reflAlias r)):=by
    unfold nativeTransportedRow reflectedField
    rw [hUR,rGrid_add,←reduce_reflect,SColor_color_commute]
    have h:=KColor_reflected_value k (reflAlias r) (colorLift (U (reflAlias r) (rGrid x))
      (v (rGrid x+reduce (reflAlias r))))
    rw [reflAlias_involution] at h
    exact h
  unfold nativeTransportedApply
  simp_rw [hr]
  have hs:=nativeTransportedRow_summable k U hU v (rGrid x)
  have he: (∑' r:Index,SColor (nativeTransportedRow k U v (rGrid x) (rIndexEquiv r)))=
      (∑' r:Index,SColor (nativeTransportedRow k U v (rGrid x) r)):=
    Equiv.tsum_eq rIndexEquiv (fun r=>SColor (nativeTransportedRow k U v (rGrid x) r))
  exact he.trans (SColor.map_tsum hs).symm

end
end XuGap.NativeReflectedTransportedBand947
#print axioms XuGap.NativeReflectedTransportedBand947.SColor_norm
#print axioms XuGap.NativeReflectedTransportedBand947.KColor_reflect
#print axioms XuGap.NativeReflectedTransportedBand947.KColor_reflected_value
#print axioms XuGap.NativeReflectedTransportedBand947.SColor_color_commute
#print axioms XuGap.NativeReflectedTransportedBand947.reflectedField_mass
#print axioms XuGap.NativeReflectedTransportedBand947.liftedKernel_norm
#print axioms XuGap.NativeReflectedTransportedBand947.bounded_native_spin_row_summable
#print axioms XuGap.NativeReflectedTransportedBand947.nativeTransportedRow_summable
#print axioms XuGap.NativeReflectedTransportedBand947.nativeTransported_reflection
