import ActualFreshCoherentProfilesJan02
import ActualIntrinsicLocalRarePrefixJan02

/-! Exact original common rare profile at the admitted strict
Lemma10.8 plateau. Its original selected representative event
uses the literal whole-color physical Z radius on the SAME Used.
No independent rare law and no additional factor. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}{I RR:Type}
 [Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (δL t:ℝ)
local notation "margin"=>δL*t*Real.sqrt A.y/16
local notation "χRare"=>actualFreshRareRadiusJan02 (Link:=Link N.val) margin
local notation "Prefix"=>Σargs:List (Link N.val),Fin args.length

/-- Original stricter derivative-zero margin δL S/16 from
§11.1 is the available common small-noise margin for actual
default and E companion sources, as supplied by their
complete genuine Lemma10.8 stencils. The new profile support
is strictly inside that margin. -/
theorem actualIntrinsicFreshRareCentralOneJan02
    (hm:0<margin)(z:A.used→ℝ)(e:Link N.val)
    (h:actualOldOccupiedUsedNoiseRadius432 A z e≤margin/4):
    actualExplicitPhysicalRareProfileJan02 A χRare z e=1:=by
  have hn:0≤actualOldOccupiedUsedNoiseRadius432 A z e:=Real.sqrt_nonneg _
  unfold actualExplicitPhysicalRareProfileJan02
  exact actualFreshRareOneJan02 margin hm e _ (by rwa [abs_of_nonneg hn])

/-- Every true selected representative of the original local
rare prefix product has a physical radius greater than
δL S/64 when the entire product is nonzero. Repeated
occurrences are retained in the prefix product but the event
appears only once on its actual distinct physical link. -/
theorem actualIntrinsicFreshRareSelectedEventJan02
    (hm:0<margin)(ps:List (Option Prefix))(z:A.used→ℝ)
    (hp:actualIntrinsicLocalRareJan02 A χRare ps z≠0)
    (e:Link N.val)(he:e∈actualIntrinsicRareSelectedLinksJan02 ps):
    margin/4<actualOldOccupiedUsedNoiseRadius432 A z e:=by
  by_contra h
  have hle:=le_of_not_gt h
  exact hp (actualIntrinsicRareSelectedPlateauZeroJan02 A χRare ps z e he
    (actualIntrinsicFreshRareCentralOneJan02 A δL t hm z e hle))

end
end Step17Source.Occupied.Marked
