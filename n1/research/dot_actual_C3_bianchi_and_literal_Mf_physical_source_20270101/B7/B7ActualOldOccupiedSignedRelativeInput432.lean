import B7ActualOldOccupiedOneUsedGraphProtectedFamily432
import ActualOldSignedNativeCenteredReplicaMove432
import Mathlib.Tactic.Group

/-! Literal physical deterministic signed relative a input of
each protected H copy, from the SAME actual raw completion.
Negative stored predecessor requires -Ad(Ubar^-1)a, not
just minus a. The true exp Lie conjugation and replica
receipts identify it with physical raw relative field.
No new Gaussian or auxiliary draw. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualReplicaPlaquette851 ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (cutF:Paper.Lattice N)(h:ActualFirstSignedChannel432)
variable (Ubar:Config N.val)(a:Link N.val×Fin 3→ℝ)

def actualOldSignedProtectedRelativeVector432(e:Link N.val)(c:Fin 3):ℝ:=
  let q:=actualOldOrdinarySignedNativeStored432 cutF h e
  if h.2 e.2 then a (q,c) else
    -∑d:Fin 3,adjColor ((Ubar q)⁻¹) c d*a (q,d)

/-- Actual exp conjugation at true physical relative input.
This is the literal known compact SU2 exponential identity
Exp(-Ad(u^-1)v)=u^-1 Exp(v)^-1 u; parameter is an actual
group algebra receipt, not numeric equality of two unrelated
held fields. -/
variable (hexp:∀u:SU2,∀v:Fin 3→ℝ,
  actualFrameExpGroup (fun c=>-∑d:Fin 3,adjColor u⁻¹ c d*v d)=
    u⁻¹*(actualFrameExpGroup v)⁻¹*u)

theorem actualOldSignedProtectedRelativeRead432
    (U:Config N.val)(e:Link N.val)
    (hU:U (actualOldOrdinarySignedNativeStored432 cutF h e)=
      actualFrameExpGroup (fun c=>a (actualOldOrdinarySignedNativeStored432 cutF h e,c))*
        Ubar (actualOldOrdinarySignedNativeStored432 cutF h e)):
    actualOldOrdinarySignedNativeField432 N cutF U h e=
      actualFrameExpGroup (actualOldSignedProtectedRelativeVector432 cutF h Ubar a e)*
        actualOldOrdinarySignedNativeField432 N cutF Ubar h e:=by
  rw [actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredValue432,hU]
  by_cases he:h.2 e.2
  · simp [actualOldSignedProtectedRelativeVector432,he]
  · simp only [he,if_false,actualOldSignedProtectedRelativeVector432,mul_inv_rev]
    rw [hexp]
    group

variable {I R:Type}[Fintype I][DecidableEq I][Fintype R]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)

def actualOldSignedProtectedHeldRelative432(z:A.used→ℝ):
    Link N.val×Fin 3→ℝ:=
  fun q=>actualOldSignedProtectedRelativeVector432 cutF h A.Ubar
    (actualOldOccupiedHeldFineLogVector432 A z) q.1 q.2

/-- The live true regular input reads the actual A.rawNative z.
The other branch is not assigned a fake frozen Lie vector. -/
theorem actualOldSignedProtectedHeldRead432(z:A.used→ℝ)(e:Link N.val)
    (hf:A.frozen (actualOldOrdinarySignedNativeStored432 cutF h e)=false):
    actualOldOrdinarySignedNativeField432 N cutF (A.rawNative z) h e=
      actualFrameExpGroup (fun c=>actualOldSignedProtectedHeldRelative432 cutF h A z (e,c))*
      actualOldOrdinarySignedNativeField432 N cutF A.Ubar h e:=
  actualOldSignedProtectedRelativeRead432 cutF h A.Ubar
    (actualOldOccupiedHeldFineLogVector432 A z) hexp (A.rawNative z) e
    (actualOldOccupiedHeldFineLogSource432 A z _ hf)

end
end Step17Source.Occupied.Marked
