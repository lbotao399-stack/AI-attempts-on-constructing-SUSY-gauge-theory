import ActualOldNativeHeldFrozenPlateauRead432
import ActualOldNativeOrderedReadRestriction432
import ActualOldNativeFrozenPlateauPhysicalExp432
import ActualOldNativeHeldTreeOneUnified432
import ActualOldNativeSameDirectionInsertionAdd432
/-! Actual held completion, including true frozen values. The
sum of the actual held active coordinates and the literal frozen
profile reconstructs the original held physical field on each
protected read at which Eq(10.6) has placed the frozen relative
log in its true plateau. No arbitrary projection of UF. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]

theorem actualOldNativeCanonicalHeldFrozenPlateauLocalArc432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (tag:Site M.val→FrameOrder)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (A:Rows (Link N.val×Fin 3) R)(V:Config M.val)(UF:Config N.val)(g:ℝ)
    (z:ActualOldOrdinaryActiveCol432 N M step.L sites r
      (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
    (dchart cfrozen t Crel:ℝ)(χ:ℝ→ℝ)
    (hd:dchart≤1)(ht:0<t)(hf:0<cfrozen)
    (hChart:Crel*t<dchart)(hscale:(Real.pi/2)*Crel≤cfrozen)
    (hχ:∀x:ℝ,0≤x→x≤1→χ x=1)
    (E:Finset (Link N.val))(B:ℝ)(hB:0≤B)
    (hRel:∀e∈E,actualFrozenLink sites step.L r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag) e=true→
      chord (UF e*((centeredReplica (n:=N.val) step.L V) e)⁻¹)≤Crel*t)
    (hLocal:∀e∈E,∀c:Fin 3,
      |actualHeldCoordinate (actualOldOrdinaryNativeWindows432 N M step.L sites r
        (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)) A g z (e,c)+
        actualOldNativeCanonicalFrozenVec432 step.L sites r
          (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag) V UF dchart cfrozen t χ (e,c)|≤B):
    let tree:=actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
    let win:=actualOldOrdinaryNativeWindows432 N M step.L sites r tree
    let w:ActualFrameInput N.val:=fun q=>actualHeldCoordinate win A g z q+
      actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen t χ q
    let wloc:=actualOldNativeMarkReadRestriction432 E w
    ‖wloc‖≤B∧∀e∈E,
      actualOldPhysicalInsertedField432 (centeredReplica step.L V) wloc e=
      actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites r A V UF g z e:=by
  intro tree win w wloc
  refine ⟨actualOldNativeMarkReadRestrictionNorm432 E w B hB hLocal,?_⟩
  intro e he
  have hwe:(fun c:Fin 3=>wloc (e,c))=(fun c:Fin 3=>w (e,c)):=by
    funext c
    exact actualOldNativeMarkReadRestrictionEq432 E w e he c
  change actualFrameExpGroup (fun c=>wloc (e,c))*((centeredReplica (n:=N.val) step.L V) e)=_
  rw [hwe]
  exact actualOldNativeCanonicalHeldFrozenPlateauRead432 step hNM tag sites r A V UF g z
    dchart cfrozen t Crel χ hd ht hf hChart hscale hχ e (hRel e he)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldFrozenPlateauLocalArc432
