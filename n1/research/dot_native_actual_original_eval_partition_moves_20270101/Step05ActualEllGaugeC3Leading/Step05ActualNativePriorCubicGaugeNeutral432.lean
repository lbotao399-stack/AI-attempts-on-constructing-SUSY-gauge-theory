import Step05ActualNativePriorUnified432
import Step05ActualNativeSignedGradient432
import Step05ActualNativeFineLinear432

/-! Literal inherited C3 leading term is unchanged by an additive
physical gauge gradient, since every one of its actual transported
first curvature leaves is the exact curl at its endpoint. This
avoids assuming arbitrary prior bank full nonlinear color invariance. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000
variable (N:ℕ+)
local instance priorGaugeNeutralN : NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopNativePriorCubicLeafGradientAdd432(A:RawTopPhysicalPotential432 N.val)
    (q:Site N.val→Fin 3→ℝ)(x:Site N.val)(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(i:Fin 3):
    rawTopDirectC3Leaf432 N (fun e a=>A e a+q e.1 a-q (advance e.1 e.2) a) x z f c i 1=
      rawTopDirectC3Leaf432 N A x z f c i 1:=by
  unfold rawTopDirectC3Leaf432
  simp_rw [rawTopPhysicalCovFaceCoeffOne432]
  unfold curl
  dsimp only
  rw [advance_comm]
  ring

theorem rawTopNativePriorCubicChannelGradientAdd432(bank:RawTopDirectC3Bank432)(A:RawTopPhysicalPotential432 N.val)
    (q:Site N.val→Fin 3→ℝ):
    rawTopDirectC3ChannelLeading432 N bank (fun e a=>A e a+q e.1 a-q (advance e.1 e.2) a)=
      rawTopDirectC3ChannelLeading432 N bank A:=by
  unfold rawTopDirectC3ChannelLeading432
  simp_rw [rawTopNativePriorCubicLeafGradientAdd432]

theorem rawTopNativePriorCubicGradientAdd432(cut center:RawTopOrdinaryCoordinate432 N)(bank:RawTopDirectC3Bank432)
    (A:RawTopPhysicalPotential432 N.val)(q:Site N.val→Fin 3→ℝ):
    rawTopDirectC3Leading432 N cut center bank (fun e a=>A e a+q e.1 a-q (advance e.1 e.2) a)=
      rawTopDirectC3Leading432 N cut center bank A:=by
  unfold rawTopDirectC3Leading432
  apply congrArg (fun s:ℝ=>s/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))
  apply Finset.sum_congr rfl
  intro h _
  let B:=rawTopOrdinarySignedPotential432 N cut center h A
  let q':=fun x a=>q (rawTopOrdinarySignedNativeSite432 N cut center h x) a
  have hA:(fun e a=>A e a+q e.1 a-q (advance e.1 e.2) a)=A+(fun e a=>q e.1 a-q (advance e.1 e.2) a):=by
    funext e a
    simp only [Pi.add_apply]
    ring
  rw [hA,rawTopNativeSignedPotentialAdd432]
  have hq:rawTopOrdinarySignedPotential432 N cut center h (fun e a=>q e.1 a-q (advance e.1 e.2) a)=
      fun e a=>q' e.1 a-q' (advance e.1 e.2) a:=by
    funext e a
    exact rawTopNativeSignedGradient432 cut center h q e a
  rw [hq]
  convert rawTopNativePriorCubicChannelGradientAdd432 N bank B q' using 1
  apply congrArg (rawTopDirectC3ChannelLeading432 N bank)
  funext e a
  simp only [Pi.add_apply]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorCubicGradientAdd432
