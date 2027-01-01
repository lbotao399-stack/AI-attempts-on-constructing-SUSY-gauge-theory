import ActualOldE2ForceOriginalChordGuard432
import ActualOldFiniteEquationMarkCommonEnvelope432

/-! Literal actual finite E2 force label and common local
coefficient price before chart choices. True selected D
flag and original carrier Bool remain structural. Good
collar fourth-jet numerical constant supplied by actual
collar math; exceptional k' priced in true merged K,
not in this local carrier. Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualNativeCollarCompensatedStartup
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n k:ℕ}[NeZero n]
variable (D:ActualOldStartupFlagGeometry432 (n:=n)){x:Site n}

def actualOldPhysicalForcePlaquette432(i:ActualOldPhysicalForceLabel432 x):OldPlaquetteIndex n:=
  match i with
  | .inl ⟨(ν,a,b,p),hp⟩=>p
  | .inr ⟨(ν,a,b,c,p),hp⟩=>p

/-- Common physical raw LOCAL carrier coefficient (no K
replacement factor). The same exact selected structural
D, p, carrier, beta,h,t on every numerical chart. -/
def actualOldPhysicalForceCommonMarkPrice432
    (β h t Ccollar:ℝ)(i:ActualOldPhysicalForceLabel432 x)(collar:Bool):ℝ:=
  let p:=actualOldPhysicalForcePlaquette432 i
  if collar then
    if actualOldStartupTouched432 D.flags p then 1/(β*h*t) else Ccollar*t^2/(β*h)
  else
    if actualOldStartupTouched432 D.flags p then
      2*(β+2*actualCollarSlope)/(β*h*t)
    else (β+2*actualCollarSlope)/(β*h)

theorem actualOldPlaquetteGlobalChordBound432(U:Config n)(p:OldPlaquetteIndex n):
    ‖plaquette U p.1 p.2.1 p.2.2-1‖≤2:=by
  rw [←actualOldPlaquetteGroupRead432 U p]
  exact (norm_sub_le _ _).trans (by rw [unitary_norm _ (fund_unitaryL _),norm_one];norm_num)

/-- Good collar ratio is the actual original protected
compensated k derivative on its literal carrier. Caller
uses true compact fourth-jet price and the same chart U;
no ratio at physical zero. -/
def ActualOldProtectedCollarPrice432(β t Ccollar:ℝ)(U:Config n):Prop:=
  ∀e:Link n,∀a:Fin 3,∀p:OldPlaquetteIndex n,
    ∀hp:p∈actualOldPhysicalDensityHitRoster e,
    ∀h:¬actualOldStartupTouched432 D.flags p,
    ‖actualOldForceCarrierLocal432 (colorRotation e a) β p U
      (.goodCollar h:ActualOldForceCarrier432 D p)‖≤Ccollar*t^3

theorem actualOldPhysicalForceCommonMarkPrice_bound432
    (hn:1<n)(β h t Ccollar:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (t0:ℝ)(hT0:t0≤t)(U:Config n)(hFlag:D.flags=actualOldStartupFlags432 t0 U)(α:Fin 2)
    (hC:ActualOldProtectedCollarPrice432 D β t Ccollar U)
    (i:ActualOldPhysicalForceLabel432 x)(collar:Bool):
    ‖actualOldCompleteRawMarkLocal432 (k:=k) β h t U α
      (actualOldPhysicalForceMark432 D x i collar)‖≤
      actualOldPhysicalForceCommonMarkPrice432 D β h t Ccollar i collar:=by
  have hz:0≤β+2*actualCollarSlope:=by linarith [actualCollarSlope_nonnegative]
  rcases i with ⟨⟨ν,a,b,p⟩,hp⟩|⟨⟨ν,a,b,c,p⟩,hp⟩
  · cases collar
    · by_cases htouch:actualOldStartupTouched432 D.flags p
      · have hW:=actualOldWilsonPhysicalIncidentBound432 (D:=D) hn β 2 (by norm_num) hz
          U (x,ν) a p hp (actualOldPlaquetteGlobalChordBound432 U p)
        have hB:=actualOldForceForwardLocalWeightedBound432 β h t hβ hh ht U α ν a b p hp
          (.wilson:ActualOldForceCarrier432 D p) _ hW
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simpa [actualOldPhysicalForceCommonMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldPhysicalForcePlaquette432,htouch,
          div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,hh.ne'] using hd
      · have hA:=(actualOldUntouchedPlaquetteNorm432 t0 U p (Finset.mem_filter.mp hp).2.1
          (by simpa [hFlag] using htouch)).trans hT0
        have hB:=actualOldWilsonForceForwardProtected432 (D:=D) hn β h t hβ hh ht hz
          U α ν a b p hp hA
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simpa [actualOldPhysicalForceCommonMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldPhysicalForcePlaquette432,htouch,
          div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,hh.ne'] using hd
    · by_cases htouch:actualOldStartupTouched432 D.flags p
      · have hB:=actualOldForceForwardLocalWeightedBound432 β h t hβ hh ht U α ν a b p hp
          (.exceptionalCollar htouch:ActualOldForceCarrier432 D p) 1
          (by simp [actualOldForceCarrierLocal432])
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simpa [actualOldPhysicalForceCommonMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldSelectedCollarCarrier432,
          actualOldPhysicalForcePlaquette432,htouch,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,hh.ne'] using hd
      · have hB:=actualOldForceForwardLocalWeightedBound432 β h t hβ hh ht U α ν a b p hp
          (.goodCollar htouch:ActualOldForceCarrier432 D p) _ (hC _ _ _ hp htouch)
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simp [actualOldPhysicalForceCommonMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldSelectedCollarCarrier432,
          actualOldPhysicalForcePlaquette432,htouch] at *
        convert hd using 1 <;> field_simp [hβ.ne',hh.ne',ht.ne'] <;> ring
  · cases collar
    · by_cases htouch:actualOldStartupTouched432 D.flags p
      · have hW:=actualOldWilsonPhysicalIncidentBound432 (D:=D) hn β 2 (by norm_num) hz
          U (retreat x ν,ν) c p hp (actualOldPlaquetteGlobalChordBound432 U p)
        have hB:=actualOldForceBackwardLocalWeightedBound432 β h t hβ hh ht U α ν a b c p hp
          (.wilson:ActualOldForceCarrier432 D p) _ hW
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simpa [actualOldPhysicalForceCommonMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldPhysicalForcePlaquette432,htouch,
          div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,hh.ne'] using hd
      · have hA:=(actualOldUntouchedPlaquetteNorm432 t0 U p (Finset.mem_filter.mp hp).2.1
          (by simpa [hFlag] using htouch)).trans hT0
        have hB:=actualOldWilsonForceBackwardProtected432 (D:=D) hn β h t hβ hh ht hz
          U α ν a b c p hp hA
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simpa [actualOldPhysicalForceCommonMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldPhysicalForcePlaquette432,htouch,
          div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,hh.ne'] using hd
    · by_cases htouch:actualOldStartupTouched432 D.flags p
      · have hB:=actualOldForceBackwardLocalWeightedBound432 β h t hβ hh ht U α ν a b c p hp
          (.exceptionalCollar htouch:ActualOldForceCarrier432 D p) 1
          (by simp [actualOldForceCarrierLocal432])
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simpa [actualOldPhysicalForceCommonMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldSelectedCollarCarrier432,
          actualOldPhysicalForcePlaquette432,htouch,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,hh.ne'] using hd
      · have hB:=actualOldForceBackwardLocalWeightedBound432 β h t hβ hh ht U α ν a b c p hp
          (.goodCollar htouch:ActualOldForceCarrier432 D p) _ (hC _ _ _ hp htouch)
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simp [actualOldPhysicalForceCommonMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldSelectedCollarCarrier432,
          actualOldPhysicalForcePlaquette432,htouch] at *
        convert hd using 1 <;> field_simp [hβ.ne',hh.ne',ht.ne'] <;> ring

end
end XuGap.ActualMicroscopicRowsU01
