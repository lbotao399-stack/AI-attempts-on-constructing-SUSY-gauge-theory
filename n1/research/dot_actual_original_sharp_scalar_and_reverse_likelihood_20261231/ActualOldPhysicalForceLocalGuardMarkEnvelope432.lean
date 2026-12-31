import ActualOldPhysicalForceCommonMarkEnvelope432

/-! Actual local common chart Wilson guard variant after
original optional defaults. Do NOT assume D.flags equals
the entire moving fine U on every numerical branch. The
literal original relevant protected chart/guard must
justify each true p-safe chord. Missing p-safe uses compact
all-real bound, with true designated owner/tail paying lost
t^-1. Good collar still needs actual protected ratio price;
exceptional is the true existing selected final K role.
Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualNativeCollarCompensatedStartup
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n k:ℕ}[NeZero n]
variable (D:ActualOldStartupFlagGeometry432 (n:=n)){x:Site n}

def actualOldPhysicalForceLocalGuardMarkPrice432
    (safe:OldPlaquetteIndex n→Bool)(β h t Ccollar:ℝ)
    (i:ActualOldPhysicalForceLabel432 x)(collar:Bool):ℝ:=
  let p:=actualOldPhysicalForcePlaquette432 i
  if collar then
    if actualOldStartupTouched432 D.flags p then 1/(β*h*t) else Ccollar*t^2/(β*h)
  else
    if safe p then (β+2*actualCollarSlope)/(β*h)
    else 2*(β+2*actualCollarSlope)/(β*h*t)

theorem actualOldPhysicalForceLocalGuardMarkPrice_bound432
    (hn:1<n)(β h t Ccollar:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (safe:OldPlaquetteIndex n→Bool)(U:Config n)(α:Fin 2)
    (hGood:∀p,safe p=true→‖plaquette U p.1 p.2.1 p.2.2-1‖≤t)
    (hC:ActualOldProtectedCollarPrice432 D β t Ccollar U)
    (i:ActualOldPhysicalForceLabel432 x)(collar:Bool):
    ‖actualOldCompleteRawMarkLocal432 (k:=k) β h t U α
      (actualOldPhysicalForceMark432 D x i collar)‖≤
      actualOldPhysicalForceLocalGuardMarkPrice432 D safe β h t Ccollar i collar:=by
  have hz:0≤β+2*actualCollarSlope:=by linarith [actualCollarSlope_nonnegative]
  rcases i with ⟨⟨ν,a,b,p⟩,hp⟩|⟨⟨ν,a,b,c,p⟩,hp⟩
  · cases collar
    · by_cases hs:¬safe p=true
      · have hW:=actualOldWilsonPhysicalIncidentBound432 (D:=D) hn β 2 (by norm_num) hz
          U (x,ν) a p hp (actualOldPlaquetteGlobalChordBound432 U p)
        have hB:=actualOldForceForwardLocalWeightedBound432 β h t hβ hh ht U α ν a b p hp
          (.wilson:ActualOldForceCarrier432 D p) _ hW
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simpa [actualOldPhysicalForceLocalGuardMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldPhysicalForcePlaquette432,hs,
          div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,hh.ne'] using hd
      · have hA:=hGood p (by simpa using hs)
        have hB:=actualOldWilsonForceForwardProtected432 (D:=D) hn β h t hβ hh ht hz
          U α ν a b p hp hA
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simpa [actualOldPhysicalForceLocalGuardMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldPhysicalForcePlaquette432,hs,
          div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,hh.ne'] using hd
    · by_cases htouch:actualOldStartupTouched432 D.flags p
      · have hB:=actualOldForceForwardLocalWeightedBound432 β h t hβ hh ht U α ν a b p hp
          (.exceptionalCollar htouch:ActualOldForceCarrier432 D p) 1
          (by simp [actualOldForceCarrierLocal432])
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simpa [actualOldPhysicalForceLocalGuardMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldSelectedCollarCarrier432,
          actualOldPhysicalForcePlaquette432,htouch,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,hh.ne'] using hd
      · have hB:=actualOldForceForwardLocalWeightedBound432 β h t hβ hh ht U α ν a b p hp
          (.goodCollar htouch:ActualOldForceCarrier432 D p) _ (hC _ _ _ hp htouch)
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simp [actualOldPhysicalForceLocalGuardMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldSelectedCollarCarrier432,
          actualOldPhysicalForcePlaquette432,htouch] at *
        convert hd using 1 <;> field_simp [hβ.ne',hh.ne',ht.ne'] <;> ring
  · cases collar
    · by_cases hs:¬safe p=true
      · have hW:=actualOldWilsonPhysicalIncidentBound432 (D:=D) hn β 2 (by norm_num) hz
          U (retreat x ν,ν) c p hp (actualOldPlaquetteGlobalChordBound432 U p)
        have hB:=actualOldForceBackwardLocalWeightedBound432 β h t hβ hh ht U α ν a b c p hp
          (.wilson:ActualOldForceCarrier432 D p) _ hW
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simpa [actualOldPhysicalForceLocalGuardMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldPhysicalForcePlaquette432,hs,
          div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,hh.ne'] using hd
      · have hA:=hGood p (by simpa using hs)
        have hB:=actualOldWilsonForceBackwardProtected432 (D:=D) hn β h t hβ hh ht hz
          U α ν a b c p hp hA
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simpa [actualOldPhysicalForceLocalGuardMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldPhysicalForcePlaquette432,hs,
          div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,hh.ne'] using hd
    · by_cases htouch:actualOldStartupTouched432 D.flags p
      · have hB:=actualOldForceBackwardLocalWeightedBound432 β h t hβ hh ht U α ν a b c p hp
          (.exceptionalCollar htouch:ActualOldForceCarrier432 D p) 1
          (by simp [actualOldForceCarrierLocal432])
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simpa [actualOldPhysicalForceLocalGuardMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldSelectedCollarCarrier432,
          actualOldPhysicalForcePlaquette432,htouch,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,hh.ne'] using hd
      · have hB:=actualOldForceBackwardLocalWeightedBound432 β h t hβ hh ht U α ν a b c p hp
          (.goodCollar htouch:ActualOldForceCarrier432 D p) _ (hC _ _ _ hp htouch)
        have hd:=div_le_div_of_nonneg_right hB hh.le
        simp [actualOldPhysicalForceLocalGuardMarkPrice432,actualOldPhysicalForceMark432,
          actualOldPhysicalForceCarrier432,actualOldSelectedCollarCarrier432,
          actualOldPhysicalForcePlaquette432,htouch] at *
        convert hd using 1 <;> field_simp [hβ.ne',hh.ne',ht.ne'] <;> ring

end
end XuGap.ActualMicroscopicRowsU01
