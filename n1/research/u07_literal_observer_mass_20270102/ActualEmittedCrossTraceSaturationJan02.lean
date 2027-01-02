import ActualOldCurrentUsedColorSaturation432
import ActualEmittedCrossTraceGaussianJan02

/-! The genuine actual current color-saturated trace coordinates
have canonical common physical image across outer completions
with the same raw/explicit-link registry and local active
location membership. Inactive links contribute no sampled
coordinates, while every actual color of active queried links
is present. Source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n:ℕ}[NeZero n]
variable {I J:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]
variable (w:Windows I (Link n×Fin 3))(v:Windows J (Link n×Fin 3))
variable (raw raw':Finset (Link n))(Z:Finset I)(Z':Finset J)
local notation "S" => actualOldUsedColorSaturated432 w raw Z
local notation "S'" => actualOldUsedColorSaturated432 v raw' Z'
local notation "W" => actualUsedCoordinateWindow w S
local notation "V" => actualUsedCoordinateWindow v S'
local notation "L" => actualOldUsedColorPhysicalLinks432 w raw Z
local notation "L'" => actualOldUsedColorPhysicalLinks432 v raw' Z'

theorem actualCrossTraceColorRangeJan02
    (hlinks:L=L')
    (hactive:∀x:Link n×Fin 3,x.1∈L→(x∈Set.range w.loc↔x∈Set.range v.loc)):
    Set.range W.loc=Set.range V.loc:=by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    have hi:(w.loc i.val).1∈L:=actualOldUsedColorSpatial432 w raw Z i.val i.property
    obtain ⟨j,hj⟩:=(hactive (w.loc i.val) hi).mp ⟨i.val,rfl⟩
    have hjS:j∈S':=by
      rw [actualOldUsedColorSaturated432,actualOldUsedCoordinates_mem432,←hlinks,hj]
      exact hi
    exact ⟨⟨j,hjS⟩,hj⟩
  · rintro ⟨j,rfl⟩
    have hj:(v.loc j.val).1∈L:=hlinks.symm ▸ actualOldUsedColorSpatial432 v raw' Z' j.val j.property
    obtain ⟨i,hi⟩:=(hactive (v.loc j.val) hj).mpr ⟨j.val,rfl⟩
    have hiS:i∈S:=by
      rw [actualOldUsedColorSaturated432,actualOldUsedCoordinates_mem432,hi]
      exact hj
    exact ⟨⟨i,hiS⟩,hi⟩

/-- Any actual full coordinate on a queried raw link is in the
literal trace subset, so unused-completion numbers never enter
this local raw field. No additional coordinate created for an
inactive link. -/
theorem actualCrossTraceRawCoordinateUsedJan02(i:I)
    (hi:(w.loc i).1∈raw):i∈S:=
  (actualOldUsedColorSaturationMem432 w raw Z i).mpr (Or.inl hi)

end
end Step17Source.Occupied.Marked
