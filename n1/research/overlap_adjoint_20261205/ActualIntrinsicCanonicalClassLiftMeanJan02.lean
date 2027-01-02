import ActualIntrinsicHeldClassLiftReplayJan02
import ActualIntrinsicGlobalNestedIntegralJan02

/-! Bind the actual class zero lift, nested trace window, and
canonical saturated held chart to the original active-row
mean theorem. The embedding is the actual physical location
equivalence restricted to the class, not an assumed matching
vector. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}{I J RR:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (B:ActualOrdinaryHeldPhysicalCoordinates N J RR)
variable (S:Finset I)(hsub:S⊆A.used)
local notation "T"=>((Finset.univ:Finset A.used).filter fun i=>i.val∈S)
local notation "WG"=>actualUsedCoordinateWindow (actualUsedCoordinateWindow A.w A.used) T
local notation "W0"=>actualUsedCoordinateWindow A.w S
local notation "VL"=>actualUsedCoordinateWindow B.w B.used
variable (himage:Set.range W0.loc=Set.range VL.loc)
local notation "hAll"=>(actualIntrinsicGlobalNestedRangeJan02 A.w A.used S hsub).trans himage
local notation "e"=>actualCrossTraceCoordinateEquivJan02 WG VL hAll

/-- Actual original class embedding of each local sampled
coordinate: its original nested trace inverse then class
subtype projection. -/
def actualIntrinsicCanonicalClassEmbedJan02:B.used↪A.used:=
  e.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
local notation "j"=>actualIntrinsicCanonicalClassEmbedJan02 A B S hsub himage

theorem actualIntrinsicCanonicalClassEmbedLocJan02(i:B.used):
    A.w.loc (j i).val=B.w.loc i.val:=by
  have h:=actualCrossTraceCoordinateAtJan02 WG VL hAll (e.symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- EXACT same master TraceLift expression, and complete
coordinate correspondence, including zero padding on class
coordinates omitted by the true resolved nested trace. -/
def actualIntrinsicCanonicalClassLiftJan02(u:B.used→ℝ):A.used→ℝ:=
  fun i=>if h:i∈T then u (e ⟨i,h⟩) else 0

theorem actualIntrinsicCanonicalClassLiftAtJan02(u:B.used→ℝ)(i:B.used):
    actualIntrinsicCanonicalClassLiftJan02 A B S hsub himage u (j i)=u i:=by
  classical
  unfold actualIntrinsicCanonicalClassLiftJan02 actualIntrinsicCanonicalClassEmbedJan02
  change (if h:(e.symm i).val∈T then u (e ⟨(e.symm i).val,h⟩) else 0)=u i
  rw [dif_pos (e.symm i).property]
  exact congrArg u (e.apply_symm_apply i)

theorem actualIntrinsicCanonicalClassLiftZeroJan02(u:B.used→ℝ)(i:A.used)
    (hi:i∉Set.range j):
    actualIntrinsicCanonicalClassLiftJan02 A B S hsub himage u i=0:=by
  unfold actualIntrinsicCanonicalClassLiftJan02
  apply dif_neg
  intro h
  apply hi
  refine ⟨e ⟨i,h⟩,?_⟩
  change (e.symm (e ⟨i,h⟩)).val=i
  rw [Equiv.symm_apply_apply]

/-- Actual original full mean at the embedded coordinate is
the true own-window masked mean replay. The selected row
source may differ on all unrelated outside columns/rows. -/
theorem actualIntrinsicCanonicalClassMeanJan02
    (hp:∀i:S,W0.patch i=VL.patch
      (actualCrossTraceCoordinateEquivJan02 W0 VL himage i))
    (hm:∀i:T,∀x∈WG.patch i,x∈WG.active↔x∈VL.active)
    (hL:∀i:T,∀x∈WG.patch i,x∈WG.active→∀r,A.rows.L r x=B.rows.L r x)
    (hf:∀i:T,∀r,(∃x∈WG.patch i,x∈WG.active∧A.rows.L r x≠0)→A.rows.f r=B.rows.f r)
    (i:B.used):
    A.w.mean A.rows (j i).val=B.w.mean B.rows i.val:=by
  have h:=actualIntrinsicCrossMaskedWindowMeanJan02 WG VL A.rows B.rows hAll
    (actualIntrinsicGlobalNestedPatchJan02 A.w B.w A.used S B.used hsub himage hp)
    hm hL hf (e.symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h
end
end Step17Source.Occupied.Marked
