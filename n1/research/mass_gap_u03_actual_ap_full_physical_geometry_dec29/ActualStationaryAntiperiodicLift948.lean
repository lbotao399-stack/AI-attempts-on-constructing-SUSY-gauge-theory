import XuGap.ActualStationaryReflectedEndpoint948
import XuGap.ActualStationaryAntiperiodicArithmetic948

/-! Original periodic and antiperiodic stationary coefficient
comparison. On an open path strip the sign of a shortest physical
lift; any different winding costs at least half the side. Closed
paths cost a full side. No loss of the actual winding labels. -/
noncomputable section
namespace XuGap.ActualStationaryAntiperiodicLift948
open scoped BigOperators
open XuGap.MagneticGrid
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryAntiperiodicArithmetic948 XuGap.ActualStationaryReflectedEndpoint948
open XuGap.ActualStationaryReflectedBandWidth948
local notation "PSite" => XuGap.ActualFiniteSU2OverlapU01.Site

theorem ap_length_turn (r:Index):indexNatLength (turnA r)=indexNatLength r := by
  unfold indexNatLength
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:i=2 <;> simp [turnA,hi]

variable {n:ℕ} [NeZero n]
theorem same_physical_endpoint (x:PSite n) (r s:Index)
    (h:physicalEndpoint x r=physicalEndpoint x s):
    ∀ i,(turnA r i:ZMod n)=(turnA s i:ZMod n):=by
  have hh:=congrArg (neutralSite n) h
  simp only [physicalEndpoint,Equiv.apply_symm_apply] at hh
  intro i
  have hhi:=congrFun hh i
  exact add_left_cancel hhi

theorem physical_open_mismatch (x:PSite n) (r s:Index)
    (h:physicalEndpoint x r=physicalEndpoint x s)
    (hne:r≠s) (hs:indexNatLength s≤ indexNatLength r):
    n≤ 2*indexNatLength r:=by
  have he:turnA r≠turnA s:=fun equ=>hne ((Function.Involutive.injective turnA_twice) equ)
  have hh:=open_mismatch n (turnA r) (turnA s) (same_physical_endpoint x r s h) he
    (by rwa [ap_length_turn,ap_length_turn])
  rwa [ap_length_turn] at hh

end XuGap.ActualStationaryAntiperiodicLift948
end
#print axioms XuGap.ActualStationaryAntiperiodicLift948.physical_open_mismatch
