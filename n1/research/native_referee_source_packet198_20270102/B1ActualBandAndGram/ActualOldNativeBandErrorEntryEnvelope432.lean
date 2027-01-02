import ActualOldNativeBandCappedEntryPrice432
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "Spin" => ActualOldNativeSpinSite432 n
local notation "Pth" => ActualOldNativeTwoBandPaths432×Fin 4

def actualOldNativeBandErrorEnvelope432(F:LiftVector→Fin 4→Fin 4→ℂ)(η K:ℝ)
    (stride:ℕ)(a:ℝ)(s t:Fin 4)(p:Pth):ℝ :=
  ‖F p.1.1.1 s p.2‖ * ‖F p.1.2.1 p.2 t‖ / (24:ℝ)^2 *
    (2*(K*η*(1+(actualOldNativeBandJoinedRoute432 p.1).length)^2)) *
    Real.exp (a*stride*((actualOldNativeBandJoinedRoute432 p.1).length+
      (actualOldNativeBandComparisonRoute432 p.1).length))

theorem actualOldNativeBandErrorEntryEnvelope432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config n)(cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (hη:0<η)(hK:0<K)(i j:Spin)(p:Pth)(c d:Fin 3):
    let E:=actualOldNativeBandError432 F U cut η K rm stride a
    E.weight i j p*‖E.coeff i j p c d‖ ≤
      if endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)=j.1 then
        actualOldNativeBandErrorEnvelope432 F η K stride a i.2 j.2 p else 0:=by
  let route:=actualOldNativeBandJoinedRoute432 p.1
  let E:=actualOldNativeBandError432 F U cut η K rm stride a
  by_cases h:endSigned i.1 route=j.1
  · change Real.exp _*‖(if endSigned i.1 route=j.1 then
        (F p.1.1.1 i.2 p.2*F p.1.2.1 p.2 j.2/(24:ℂ)^2*
          actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 route)) •
          actualOldNativeBandCappedDifference432 U i.1 η K p.1 else 0) c d‖≤
        if endSigned i.1 route=j.1 then actualOldNativeBandErrorEnvelope432 F η K stride a i.2 j.2 p else 0
    rw [if_pos h,if_pos h]
    change Real.exp _*‖(F p.1.1.1 i.2 p.2*F p.1.2.1 p.2 j.2/(24:ℂ)^2*
          actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 route)) *
          actualOldNativeBandCappedDifference432 U i.1 η K p.1 c d‖≤_
    rw [norm_mul,norm_mul,norm_div,norm_mul,norm_pow]
    rw [actualOldNativeCutReadPhaseNorm432,mul_one]
    rw [show ‖(24:ℂ)‖=(24:ℝ) by norm_num]
    unfold actualOldNativeBandErrorEnvelope432
    have hp:=actualOldNativeBandCappedEntryPrice432 U i.1 η K p.1 c d hη hK
    let w:=Real.exp (a*stride*((actualOldNativeBandJoinedRoute432 p.1).length+
      (actualOldNativeBandComparisonRoute432 p.1).length))
    let q:=‖F p.1.1.1 i.2 p.2‖*‖F p.1.2.1 p.2 j.2‖/(24:ℝ)^2
    let b:=2*(K*η*(1+(actualOldNativeBandJoinedRoute432 p.1).length)^2)
    change w*(q*‖actualOldNativeBandCappedDifference432 U i.1 η K p.1 c d‖)≤q*b*w
    calc
      _ ≤ w*(q*b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by dsimp [q];positivity)) (by dsimp [w];positivity)
      _ = _:=by ring
  · change Real.exp _*‖(if endSigned i.1 route=j.1 then _ else (0:ActualColorBlock)) c d‖≤
        if endSigned i.1 route=j.1 then _ else 0
    rw [if_neg h,if_neg h]
    simp

theorem actualOldNativeBandEndInjective432(p:List Step):Function.Injective (fun x:Site n=>endSigned x p):=by
  induction p with
  | nil=>intro x y h;exact h
  | cons s ps ih=>
    intro x y h
    have hh:stepEnd x s=stepEnd y s:=ih h
    cases s with
    | inl μ=>exact by simpa [stepEnd,retreat_advance] using congrArg (fun z=>retreat z μ) hh
    | inr μ=>exact by simpa [stepEnd,advance_retreat] using congrArg (fun z=>advance z μ) hh
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorEntryEnvelope432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandEndInjective432
