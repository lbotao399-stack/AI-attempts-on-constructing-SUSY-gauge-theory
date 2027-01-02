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

/-- Genuine canonical active-coordinate map is disjoint from frozen
physical links. Every omitted active color is exactly zero. -/
theorem actualOldNativeCanonicalFrozenHeldCoordinateZero432
    (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (A:Rows (Link N.val×Fin 3) R)(g:ℝ)
    (z:ActualOldOrdinaryActiveCol432 N M L sites r tree→ℝ)
    (e:Link N.val)(c:Fin 3)(he:actualFrozenLink sites L r tree e=true):
    actualHeldCoordinate (actualOldOrdinaryNativeWindows432 N M L sites r tree) A g z (e,c)=0:=by
  classical
  unfold actualHeldCoordinate
  split
  · rename_i hw
    obtain ⟨i,hi⟩:=hw
    have ha:=i.property
    change (i.val:Link N.val×Fin 3)∈actualOldOrdinaryActiveCols432 N M L sites r tree at ha
    change i.val=(e,c) at hi
    rw [hi] at ha
    simp only [actualOldOrdinaryActiveCols432,Finset.mem_filter,Finset.mem_univ,true_and,
      actualActiveLink,he,Bool.not_true,Bool.and_false] at ha
    contradiction
  · rfl

theorem actualOldNativeCanonicalHeldFrozenPlateauRead432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (tag:Site M.val→FrameOrder)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (A:Rows (Link N.val×Fin 3) R)(V:Config M.val)(UF:Config N.val)(g:ℝ)
    (z:ActualOldOrdinaryActiveCol432 N M step.L sites r
      (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
    (dchart cfrozen t Crel:ℝ)(χ:ℝ→ℝ)
    (hd:dchart≤1)(ht:0<t)(hf:0<cfrozen)
    (hChart:Crel*t<dchart)(hscale:(Real.pi/2)*Crel≤cfrozen)
    (hχ:∀x:ℝ,0≤x→x≤1→χ x=1)
    (e:Link N.val)
    (hRel:actualFrozenLink sites step.L r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag) e=true→
      chord (UF e*((centeredReplica (n:=N.val) step.L V) e)⁻¹)≤Crel*t):
    let tree:=actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
    let win:=actualOldOrdinaryNativeWindows432 N M step.L sites r tree
    let w:ActualFrameInput N.val:=fun q=>actualHeldCoordinate win A g z q+
      actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen t χ q
    actualOldPhysicalInsertedField432 (centeredReplica step.L V) w e=
      actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites r A V UF g z e:=by
  intro tree win w
  by_cases he:actualFrozenLink sites step.L r tree e=true
  · have hw:(fun c:Fin 3=>w (e,c))=(fun c=>actualOldNativeFrozenLogProfile432
        (UF e*((centeredReplica (n:=N.val) step.L V) e)⁻¹) dchart cfrozen t χ c):=by
      funext c
      unfold w
      rw [show actualHeldCoordinate win A g z (e,c)=0 from
        actualOldNativeCanonicalFrozenHeldCoordinateZero432 step.L sites r tree A g z e c he]
      simp [actualOldNativeCanonicalFrozenVec432,he,actualOldNativeFrozenRawLogVec432]
    change actualFrameExpGroup (fun c=>w (e,c))*((centeredReplica (n:=N.val) step.L V) e)=_
    rw [hw,actualOldNativeFrozenPlateauFromRelativeCopy432 _ _ dchart cfrozen t Crel χ
      hd ht hf (hRel he) hChart hscale hχ]
    unfold actualOldNativeCanonicalHeldRaw432 actualHeldNativeField
    change UF e=if actualFrozenLink sites step.L r tree e then UF e else _
    rw [if_pos he]
  · have hw:(fun c:Fin 3=>w (e,c))=(fun c=>actualHeldCoordinate win A g z (e,c)):=by
      funext c
      simp [w,actualOldNativeCanonicalFrozenVec432,he]
    change actualFrameExpGroup (fun c=>w (e,c))*((centeredReplica (n:=N.val) step.L V) e)=_
    rw [hw]
    unfold actualOldNativeCanonicalHeldRaw432 actualHeldNativeField
    change _=if actualFrozenLink sites step.L r tree e then UF e else _
    rw [if_neg he]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalFrozenHeldCoordinateZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldFrozenPlateauRead432
