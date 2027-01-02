import Step05ActualNativeSignedFineBasisSupport432
import Step05ActualNativeSignedWaveGeometry432
import Step05ActualNativePhysicalJetPolarPrice432

/-! Signed physical stored read map for every numbered tensor slot.
Actual negative signed axis uses predecessor, with sign on the
basis value. It is a bijection of the original physical stored
link/color labels, not a replacement orientation or shortest path. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "V"=>RawTopPhysicalPotential432 N.val

def rawTopNativeSignedStoredSlot432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(q:S):S:=
  let x:=rawTopOrdinarySignedNativeSite432 N cut center h q.1.1
  let j:=h.1 q.1.2
  if h.2 q.1.2 then ((x,j),q.2) else ((retreat x j,j),q.2)

theorem rawTopNativeSignedStoredSlotInjective432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432):
    Function.Injective (rawTopNativeSignedStoredSlot432 N cut center h):=by
  intro q r he
  have ha:h.1 q.1.2=h.1 r.1.2:=by
    have hh:=congrArg (fun s:S=>s.1.2) he
    unfold rawTopNativeSignedStoredSlot432 at hh
    split at hh <;> split at hh <;> exact hh
  have ha':q.1.2=r.1.2:=h.1.injective ha
  have hc:q.2=r.2:=by
    have hh:=congrArg (fun s:S=>s.2) he
    unfold rawTopNativeSignedStoredSlot432 at hh
    split at hh <;> split at hh <;> exact hh
  have hx:q.1.1=r.1.1:=by
    apply rawTopNativeSignedSiteInjective432 (N:=N) cut center h
    have hh:=congrArg (fun s:S=>s.1.1) he
    unfold rawTopNativeSignedStoredSlot432 at hh
    rw [ha'] at hh
    by_cases H:h.2 r.1.2=true
    · simpa [H] using hh
    · have hh':retreat (rawTopOrdinarySignedNativeSite432 N cut center h q.1.1) (h.1 r.1.2)=
          retreat (rawTopOrdinarySignedNativeSite432 N cut center h r.1.1) (h.1 r.1.2):=by simpa [H] using hh
      simpa [advance_retreat] using congrArg (fun x=>advance x (h.1 r.1.2)) hh'
  exact Prod.ext (Prod.ext hx ha') hc

def rawTopNativeSignedStoredSlotEquiv432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432):S≃S:=
  Equiv.ofBijective (rawTopNativeSignedStoredSlot432 N cut center h)
    ((Finite.injective_iff_bijective).mp (rawTopNativeSignedStoredSlotInjective432 N cut center h))

theorem rawTopNativeSignedBasisSlotRead432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(q r:S):
    rawTopOrdinarySignedPotential432 N cut center h (rawTopNativePhysicalJetBasis432 q) r.1 r.2=
      (if h.2 r.1.2 then 1 else -1:ℝ)* (if rawTopNativeSignedStoredSlot432 N cut center h r=q then 1 else 0):=by
  classical
  unfold rawTopOrdinarySignedPotential432 rawTopNativePhysicalJetBasis432 rawTopNativeSignedStoredSlot432
  by_cases hs:h.2 r.1.2=true <;> simp [hs] <;> split <;> simp_all
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedStoredSlotInjective432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedBasisSlotRead432
