import Step05ActualNativeJointAllLiftedBasis432
import Step05ActualNativeCrossPeriodNumberedDerivative432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable (N M:ℕ+)
local instance jointNumN:NeZero N.val:=⟨N.ne_zero⟩
local instance jointNumM:NeZero M.val:=⟨M.ne_zero⟩
theorem rawTopNativeJointAllNumberedRead432{k:ℕ}(q:Fin k→RawTopNativeLiftedAllSlot432)
    (t:Fin k→ℝ)(P:ℕ)(hN:2*P<N.val)(hM:2*P<M.val)
    (s:RawTopNativeLiftedAllSlot432)
    (hq:∀i j,|rawTopNativeLiftedAllCoordinate432 (q i) j|≤(P:ℤ))
    (hs:∀j,|rawTopNativeLiftedAllCoordinate432 s j|≤(P:ℤ)):
    rawTopNativeJointAllRead432 N M (rawTopNativeNumberedParameterCLM432
      (fun i=>rawTopNativeJointAllBasis432 N M (rawTopNativeJointAllPeriodize432 N M (q i))) t)
      (rawTopNativeJointAllPeriodize432 N M s)=
      ∑i:Fin k,t i * (if s=q i then 1 else 0):=by
  classical
  change (rawTopNativeJointAllReadCLM432 N M (∑i:Fin k,t i•rawTopNativeJointAllBasis432 N M
      (rawTopNativeJointAllPeriodize432 N M (q i)))) (rawTopNativeJointAllPeriodize432 N M s)=_
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change t i * rawTopNativeJointAllRead432 N M (rawTopNativeJointAllBasis432 N M (rawTopNativeJointAllPeriodize432 N M (q i)))
    (rawTopNativeJointAllPeriodize432 N M s)=_
  rw [rawTopNativeJointAllLiftedBasisRead432 N M P hN hM (q i) s (hq i) hs]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointAllNumberedRead432
