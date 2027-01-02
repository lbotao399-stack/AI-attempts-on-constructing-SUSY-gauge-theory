import ActualFirstCompactNativeMIDPhysicalRead432
import ActualFirstNativeMIDCore432

/-! Literal original native first hard MID of a physical raw inserted
identity field. The actual native→Paper inverse eliminates hV, so
this is the same original first hard MID, not a separately fitted
curve or independently chosen soft tangent. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Topology
open Filter
noncomputable section
set_option quotPrecheck false
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "A"=>ActualFrameInput (N*2).val

theorem actualFirstCompactNativeMIDInsertionSame432(a:A)(t:ℝ):
    actualFirstNativeMID432 N cutF cutN (actualOldPhysicalInsertedField432 (fun _=>1) (t • a))=
      actualFirstCompactNativeMIDField432 N (actualFirstCompactPhysicalHardRoot432 N cutF cutN) a t:=by
  exact actualFirstCompactMIDSamePhysicalRead432 N cutF cutN
    (fun s=>actualFirstNativeFieldToPaper432 (N*2) cutF (actualOldPhysicalInsertedField432 (fun _=>1) (s • a)))
    a (fun s=>actualFirstNativeFieldSourceInverse432 (N*2) cutF _) t

theorem actualFirstCompactNativeMIDInsertionLogTangent432(a:A):
    HasDerivAt (fun t:ℝ=>fun q:Link N.val×Fin 3=>actualOldCompactLogVector432
      (actualFirstNativeMID432 N cutF cutN (actualOldPhysicalInsertedField432 (fun _=>1) (t • a)) q.1) q.2)
      (actualFirstCompactNativeMIDScalarTangent432 N (actualFirstCompactPhysicalHardRoot432 N cutF cutN) a) 0:=by
  simp_rw [actualFirstCompactNativeMIDInsertionSame432]
  exact actualFirstCompactNativeMIDLogInputTangent432 N (actualFirstCompactPhysicalHardRoot432 N cutF cutN) a

theorem actualFirstCompactNativeMIDInsertionLogReentry432(a:A):
    ∀ᶠ t in 𝓝 (0:ℝ),actualOldPhysicalInsertedField432 (fun _=>1)
      (actualFirstCompactNativeMIDLogInput432 N (actualFirstCompactPhysicalHardRoot432 N cutF cutN) a t)=
      actualFirstNativeMID432 N cutF cutN (actualOldPhysicalInsertedField432 (fun _=>1) (t • a)):=by
  filter_upwards [actualFirstCompactNativeMIDLogInputReentry432 N (actualFirstCompactPhysicalHardRoot432 N cutF cutN) a] with t ht
  rw [actualFirstCompactNativeMIDInsertionSame432]
  exact ht
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompactNativeMIDInsertionSame432
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompactNativeMIDInsertionLogTangent432
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompactNativeMIDInsertionLogReentry432
