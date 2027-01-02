import ActualOldComponentHeldRawAgreement432
import ActualOldFrameExpSmooth432
import Mathlib.Topology.Maps.Proper.Basic
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01 MeasureTheory
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-- The actual fundamental embedding is continuous injective, with
compact domain. Entrywise Borel implies Borel of the actual SU2
field, not an arbitrary measurable choice. -/
theorem actualOldNativeSU2FromEntriesBorel432 {Z:Type}[MeasurableSpace Z](u:Z→SU2)
    (he:∀i j:Fin 2,Measurable (fun z=>fundamental (u z) i j)):Measurable u:=by
  let f:SU2→(Fin 2→Fin 2→ℂ):=fun v i j=>fundamental v i j
  have hfm:Continuous (fundamental:SU2→Mat2):=by
    unfold fundamental ActualSU2HaarU01.mat
    exact continuous_subtype_val.comp continuous_subtype_val
  have hf:Continuous f:=by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply j).comp ((continuous_apply i).comp hfm)
  have hi:Function.Injective f:=by
    intro u v huv
    apply ActualSU2HaarU01.mat_injective
    ext i j
    exact congrFun (congrFun huv i) j
  have hm:Measurable (fun z=>f (u z)):=by
    exact measurable_pi_iff.mpr (fun i=>measurable_pi_iff.mpr (he i))
  apply measurable_of_isClosed
  intro C hc
  have hc':IsClosed (f '' C):=(hc.isCompact.image hf).isClosed
  have hset:u ⁻¹' C=(fun z=>f (u z)) ⁻¹' (f '' C):=by
    ext z
    change u z∈C↔f (u z)∈f '' C
    constructor
    · intro h;exact ⟨u z,h,rfl⟩
    · rintro ⟨v,h,hv⟩
      rw [←hi hv]
      exact h
  rw [hset]
  exact hm hc'.measurableSet

theorem actualOldNativeHeldExpGroupBorel432:
    Measurable (actualFrameExpGroup: (Fin 3→ℝ)→SU2):=by
  apply actualOldNativeSU2FromEntriesBorel432
  intro i j
  simp only [actualFrameExpGroupMatrix]
  exact (actualFrameExpEntrySmooth432 i j).continuous.measurable

variable {n:ℕ}[NeZero n]{I R:Type}[Fintype I][DecidableEq I][Fintype R]
theorem actualOldNativeHeldCoordinateBorel432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)(g:ℝ)(q:Link n×Fin 3):
    Measurable (fun z:I→ℝ=>actualHeldCoordinate w A g z q):=by
  classical
  unfold actualHeldCoordinate
  split
  · exact measurable_const.add (measurable_const.mul (measurable_pi_apply _))
  · exact measurable_const

theorem actualOldNativeHeldRawFieldBorel432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)(g:ℝ)
    (Ubar UF:Config n)(frozen:Link n→Bool):
    Measurable (actualHeldNativeField w A g Ubar UF frozen):=by
  apply measurable_pi_iff.mpr
  intro e
  unfold actualHeldNativeField
  split
  · exact measurable_const
  · apply Measurable.mul _ measurable_const
    apply actualOldNativeHeldExpGroupBorel432.comp
    exact measurable_pi_iff.mpr (fun c=>actualOldNativeHeldCoordinateBorel432 w A g (e,c))

theorem actualOldNativeHeldCompletionBorel432
    (used:Finset I)(unused:I→ℝ):
    Measurable (fun x:used→ℝ=>actualHeldCompletion used x unused):=by
  apply measurable_pi_iff.mpr
  intro i
  unfold actualHeldCompletion
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem actualOldNativeHeldUsedRawFieldBorel432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)(y:ℝ)
    (Ubar UF:Config n)(frozen:Link n→Bool)(used:Finset I)(unused:I→ℝ):
    Measurable (fun x:used→ℝ=>actualHeldNativeField w A (Real.sqrt y)⁻¹ Ubar UF frozen
      (actualHeldCompletion used x unused)):=
  (actualOldNativeHeldRawFieldBorel432 w A (Real.sqrt y)⁻¹ Ubar UF frozen).comp
    (actualOldNativeHeldCompletionBorel432 used unused)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldRawFieldBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldUsedRawFieldBorel432
