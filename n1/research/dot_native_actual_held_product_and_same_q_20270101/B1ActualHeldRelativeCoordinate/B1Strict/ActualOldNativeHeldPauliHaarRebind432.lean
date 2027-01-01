import ActualOldNativePauliHaarMeasureRebind432
import ActualOldNativeHeldProfileRegistration432
/-! Literal original active held compact link uses right translated
native exp. Its exact relative Uheld * replica^-1 recovers the
same active three-color coordinate. No change of owner tag/roster
or new independent interacting Haar weight. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualGeneratedAffineMask851 XuGap.ActualReplicaPlaquette851 XuGap.Sprint19
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance b1HaarN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1HaarM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1HaarMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (tag:Site M.val→FrameOrder)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (A:Rows (Link N.val×Fin 3) R)(g:ℝ)
local instance b1HaarAct : DecidableEq
  (ActualOldOrdinaryActiveCol432 N M step.L sites r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)):=Classical.decEq _
variable (z:ActualOldOrdinaryActiveCol432 N M step.L sites r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
variable (W:Config M.val)(UF:Config N.val)
def actualOldNativeHeldPauliCoord432(e:Link N.val):Fin 3→ℝ:=
  fun c=>actualHeldCoordinate (actualOldOrdinaryNativeWindows432 N M step.L sites r tree) A g z (e,c)
theorem actualOldNativeHeldPauliRadiusEq432(e:Link N.val):
    actualOldNativePauliRadius432 (actualOldNativeHeldPauliCoord432 step hNM tag sites r A g z e)=
      actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites r A g z e:=rfl
theorem actualOldNativeHeldRelativePauliEq432(e:Link N.val)
    (hAct:actualActiveLink sites step.L r tree e=true)
    (hcap:actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites r A g z e<Real.pi/2):
    actualOldNativePauliLog432
      (actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites r A W UF g z e*
        (centeredReplica (n:=N.val) step.L W e)⁻¹)=
      actualOldNativeHeldPauliCoord432 step hNM tag sites r A g z e:=by
  rw [actualOldNativeCanonicalHeldProfileFieldActive432 step hNM tag sites r A g z W UF e hAct]
  rw [mul_assoc,mul_inv_cancel,mul_one]
  apply actualOldNativePauliLogFrame432
  exact hcap
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldRelativePauliEq432
