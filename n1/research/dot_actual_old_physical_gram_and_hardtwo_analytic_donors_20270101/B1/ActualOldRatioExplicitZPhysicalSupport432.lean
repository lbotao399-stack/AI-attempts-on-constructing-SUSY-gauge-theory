import ActualOldRatioColorPacketClosure432
import ActualOldCurrentUsedColorSaturation432

/-! A changed scalar endpoint color changes explicit Z
indices but NOT its true physical link/read footprint.
For actual linkwise midpoint windows, the original full
component window union is unchanged whenever the raw links
and physical explicit-Z endpoint link image agree. Both
original subsets have the SAME proof-only saturated Used
marginal; no altered graph support or new Gaussian.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open Matrix MeasureTheory
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (w:Windows I (Link n×Fin 3))(S:Finset (Link n))
variable (Z Z':Finset I)
local notation "loc"=>fun i:I=>(w.loc i).1

theorem actualOldRatioPhysicalExplicitZSatSame432
    (h:Z.image loc=Z'.image loc):
    actualOldUsedColorSaturated432 w S Z=
      actualOldUsedColorSaturated432 w S Z':=by
  unfold actualOldUsedColorSaturated432 actualOldUsedColorPhysicalLinks432
  rw [h]

theorem actualOldRatioUsedPhysicalImageSame432
    (h:Z.image loc=Z'.image loc):
    (actualOldComponentCoordinates432 w S Z).image loc=
      (actualOldComponentCoordinates432 w S Z').image loc:=by
  unfold actualOldComponentCoordinates432
  rw [Finset.image_union,Finset.image_union,h]

/-- This is an exact equality of the original P.columns
support extension through literal w.patch, before graph.
No need to replace scalar endpoint indices in the actual
original integrated term. -/
theorem actualOldRatioUsedWindowUnionColorBlind432
    (h:Z.image loc=Z'.image loc)
    (hPatch:∀i j:I,loc i=loc j→w.patch i=w.patch j):
    (actualOldComponentCoordinates432 w S Z).biUnion w.patch=
      (actualOldComponentCoordinates432 w S Z').biUnion w.patch:=by
  classical
  have hp:=actualOldRatioUsedPhysicalImageSame432 w S Z Z' h
  ext c
  constructor
  · intro hc
    obtain ⟨i,hi,hc⟩:=Finset.mem_biUnion.mp hc
    have hI:loc i∈(actualOldComponentCoordinates432 w S Z).image loc:=
      Finset.mem_image.mpr ⟨i,hi,rfl⟩
    rw [hp] at hI
    obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hI
    exact Finset.mem_biUnion.mpr ⟨j,hj,by simpa [hPatch i j he.symm] using hc⟩
  · intro hc
    obtain ⟨i,hi,hc⟩:=Finset.mem_biUnion.mp hc
    have hI:loc i∈(actualOldComponentCoordinates432 w S Z').image loc:=
      Finset.mem_image.mpr ⟨i,hi,rfl⟩
    rw [←hp] at hI
    obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hI
    exact Finset.mem_biUnion.mpr ⟨j,hj,by simpa [hPatch i j he.symm] using hc⟩

/-- Both original true Used sets inject into the exact same
saturated physical color domain. The original normalized
complex principal-covariance marginal then returns each
original observer independently, with no changed precision. -/
theorem actualOldRatioSameUsedColorSatContains432
    (h:Z.image loc=Z'.image loc):
    actualOldComponentCoordinates432 w S Z⊆actualOldUsedColorSaturated432 w S Z∧
    actualOldComponentCoordinates432 w S Z'⊆actualOldUsedColorSaturated432 w S Z:=by
  refine ⟨actualOldUsedColorSaturatedContains432 w S Z,?_⟩
  rw [actualOldRatioPhysicalExplicitZSatSame432 w S Z Z' h]
  exact actualOldUsedColorSaturatedContains432 w S Z'

end
end Step17Source.Occupied.Marked
