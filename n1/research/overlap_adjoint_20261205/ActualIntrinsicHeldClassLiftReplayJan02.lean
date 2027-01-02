import ActualIntrinsicRareClassLiftReplayJan02
import ActualIntrinsicMaskedWindowReplayJan02

/-! Actual held physical coordinates, hard radius and raw
SU2 reconstruction across global class and canonical saturated
local trace. Only the requested true link is compared. Its
full active colors must be present in both actual Used sets;
no equality of outside full chart means or completions. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I J RR:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (B:ActualOrdinaryHeldPhysicalCoordinates N J RR)
variable (j:B.used↪A.used)
variable (hloc:∀i,(A.w.loc (j i).val)=(B.w.loc i.val))
variable (z:A.used→ℝ)(u:B.used→ℝ)
variable (hZ:∀i,z (j i)=u i)
variable (hy:A.y=B.y)
variable (e:Link N.val)
variable (ha:∀c:Fin 3,(e,c)∈Set.range A.w.loc↔(e,c)∈Set.range B.w.loc)
variable (hBU:∀i:J,(B.w.loc i).1=e→i∈B.used)
variable (hmean:∀i:B.used,(B.w.loc i.val).1=e→A.w.mean A.rows (j i).val=B.w.mean B.rows i.val)

/-- Every active color of this actual raw/read-link has
the original own-window mean plus the same standardized
noise value. Inactive color (tree or frozen) remains zero. -/
theorem actualIntrinsicHeldColorClassLiftReplayJan02(c:Fin 3):
    actualHeldCoordinate A.w A.rows (Real.sqrt A.y)⁻¹
      (actualHeldCompletion A.used z A.unused) (e,c)=
    actualHeldCoordinate B.w B.rows (Real.sqrt B.y)⁻¹
      (actualHeldCompletion B.used u B.unused) (e,c):=by
  classical
  by_cases h:(e,c)∈Set.range B.w.loc
  · obtain ⟨k,hk⟩:=h
    let b:B.used:=⟨k,hBU k (congrArg Prod.fst hk)⟩
    have hl:A.w.loc (j b).val=(e,c):=(hloc b).trans hk
    rw [←hl,actualHeldCoordinate_at]
    rw [show A.w.loc (j b).val=B.w.loc b.val from hloc b,actualHeldCoordinate_at]
    have h1:actualHeldCompletion A.used z A.unused (j b).val=z (j b):=by
      simp [actualHeldCompletion,(j b).property]
    have h2:actualHeldCompletion B.used u B.unused b.val=u b:=by
      simp [actualHeldCompletion,b.property]
    rw [h1,h2,hmean b (congrArg Prod.fst hk),hZ b,hy]
  · have h':(e,c)∉Set.range A.w.loc:=fun h0=>h ((ha c).mp h0)
    rw [actualHeldCoordinate,dif_neg (show ¬∃i,A.w.loc i=(e,c) from h'),
      actualHeldCoordinate,dif_neg (show ¬∃i,B.w.loc i=(e,c) from h)]

theorem actualIntrinsicHeldRadiusClassLiftReplayJan02:
    actualOldOccupiedHeldPhysicalRadius432 A z e=
      actualOldOccupiedHeldPhysicalRadius432 B u e:=by
  unfold actualOldOccupiedHeldPhysicalRadius432
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [actualIntrinsicHeldColorClassLiftReplayJan02 A B j hloc z u hZ hy e ha hBU hmean c]

/-- The raw physical reconstruction on that actual link. Same
frozen bit, held frozen field or copied reference as applicable.
No independent exp/log chart or physical mass assumption. -/
theorem actualIntrinsicHeldRawClassLiftReplayJan02
    (hfrozen:A.frozen e=B.frozen e)
    (hUF:A.frozen e=true→A.UF e=B.UF e)
    (hbar:A.frozen e=false→A.Ubar e=B.Ubar e):
    A.rawNative z e=B.rawNative u e:=by
  unfold ActualOrdinaryHeldPhysicalCoordinates.rawNative actualHeldNativeField
  cases h:A.frozen e
  · have hB:B.frozen e=false:=hfrozen.symm.trans h
    simp only [h,hB,Bool.false_eq_true,if_false]
    rw [hbar h]
    congr 2
    funext c
    exact actualIntrinsicHeldColorClassLiftReplayJan02 A B j hloc z u hZ hy e ha hBU hmean c
  · have hB:B.frozen e=true:=hfrozen.symm.trans h
    simp only [h,hB,if_true]
    exact hUF h
end
end Step17Source.Occupied.Marked
