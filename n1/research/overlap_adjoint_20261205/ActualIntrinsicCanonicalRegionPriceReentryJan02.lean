import ActualIntrinsicCanonicalRegionFromKeepJan02
import ActualCanonicalRegionPrimitivePriceBoundJan02

/-! Actual selected region primitive source reentry on the
same fixed original master path types, same physical
repaired endpoints and selected ordinal. No independent
wordCap function. Genuine uniform physical primitive
coefficient bounds remain required, not identity-field
bounds. Source-only dependent coimport pending. -/
namespace Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.OriginalCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Read Key I Chart:Type}{q:ℕ}
 [Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "FS"=>Slot N.val
variable [LinearOrder FS]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
variable (Fmaster Vmaster:Paper.GaugeField N)
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (readF readVs query:(Paper.Lattice N×Fin 4)→List Read)(j:Fin q)
variable (d:ActualExplicitMasterRegionSelectionsJan02 T prior Fmaster Vmaster regionOf readF readVs query j)
variable (Fc Vsc:Chart→Paper.GaugeField N)
local notation "FX"=>fun t:Option Chart=>t.elim Fmaster Fc
local notation "VX"=>fun t:Option Chart=>t.elim Vmaster Vsc
local notation "S1" z=>fixedNewestSign T FX VX none regionOf readF readVs query j d.sKeep (some z)
local notation "S0" z=>fixedOlderSign T FX VX none regionOf readF readVs query j d.sKeep (some z)
local notation "G1" z=>fixedNewestGraph T prior FX VX none regionOf readF readVs query j d.gKeep (some z)
local notation "G0" z=>fixedOlderGraph T prior FX VX none regionOf readF readVs query j d.gKeep (some z)
local notation "Rphys" z=>fixedSignRegion T FX VX none regionOf readF readVs query j d.sKeep d.terms d.guard (some z)
local notation "choice" i z=>fixedDressedChoice T prior FX VX none regionOf readF readVs query j
  d.sKeep d.gKeep d.terms d.guard (d.choices.get i) (some z)
local notation "shape" z=>fun i l=>Equiv.refl ((G1 z).bank.Path i l)

/-- The four actual original per-path prices are on the
immutable selected master finite path type. Every price
dominates the SAME corresponding physical Some z read.
The old/new shape does not reduce to a coefficient sample
at the arbitrary identity master. -/
structure ActualIntrinsicCanonicalRegionPrimitiveReceiptJan02 where
  prices:ActualExplicitMasterRegionPrimitivePricesJan02 T prior Fmaster Vmaster regionOf readF readVs query j d
  signNew:∀z:Chart,∀i l p,‖(S1 z).bank.coef i l p‖≤prices.signNew i l p
  signOld:∀z:Chart,∀i l p,‖(S0 z).bank.coef i l p‖≤prices.signOld i l p
  graphNew:∀z:Chart,∀i l p,‖(G1 z).bank.coef i l p‖≤prices.graphNew i l p
  graphOld:∀z:Chart,∀i l p,‖(G0 z).bank.coef i l p‖≤prices.graphOld i l p

variable (P:ActualIntrinsicCanonicalRegionPrimitiveReceiptJan02 T prior Fmaster Vmaster
  regionOf readF readVs query j d Fc Vsc)

/-- Price uses literal master picked ordinal. No outer
supremum over numeric word labels and no path reselection. -/
def actualIntrinsicCanonicalRegionPrimitiveWordPriceJan02(i:Fin d.choices.length):ℝ:=
  actualExplicitMasterRegionPriceFromPrimitivesJan02 T prior Fmaster Vmaster
    regionOf readF readVs query j d P.prices i

/-- Exact same physical path price formula after original
choice relabeling in the common base. Both finite banks use
the immutable base label type. The original pull maps
are identities on full path labels, not an arbitrary
bijection picked by numerical equality. -/
theorem actualIntrinsicCanonicalRegionPhysicalPriceRebindJan02(i:Fin d.choices.length)(z:Chart):
    actualDressedRegionWordPriceJan02 (G1 z).bank (liftSpin spinJ) (G0 z).bank
      (shape z) P.prices.graphNew P.prices.graphOld (Rphys z)
      P.prices.signNew P.prices.signOld (choice i z)=
      actualIntrinsicCanonicalRegionPrimitiveWordPriceJan02 T prior Fmaster Vmaster
        regionOf readF readVs query j d P i:=by
  unfold actualIntrinsicCanonicalRegionPrimitiveWordPriceJan02
    actualExplicitMasterRegionPriceFromPrimitivesJan02 actualDressedRegionWordPriceJan02
  simp [fixedDressedChoice,fixedSignRegion,pullBareDuhamel,pullBareQuad,
    pullNumberDuhamel,pullNumberQuad,pullNumberAd,pullBareAd,pullBareAdStep,pullNumberStep,
    actualBareWordPriceJan02,actualNumberWordPriceJan02,actualBareDuhamelPriceJan02,
    actualNumberDuhamelPriceJan02,actualBareDeltaPriceJan02,actualNumberDeltaPriceJan02,
    actualBareAdPriceJan02,actualNumberAdPriceJan02,actualBareQuadPriceJan02,
    actualNumberQuadPriceJan02,actualBareDuhamelDegreeJan02,actualNumberDuhamelDegreeJan02,
    actualOldSameBareQuadRelabel432,actualOldNumberQuadPull432]

theorem actualIntrinsicCanonicalRegionPhysicalWordCapJan02(i:Fin d.choices.length)(z:Chart):
    ‖(actualExplicitMasterRegionPhysicalWordJan02 T prior Fmaster Vmaster
      regionOf readF readVs query j d Fc Vsc i z).term.1‖≤
      actualIntrinsicCanonicalRegionPrimitiveWordPriceJan02 T prior Fmaster Vmaster
        regionOf readF readVs query j d P i:=by
  rw [←actualIntrinsicCanonicalRegionPhysicalPriceRebindJan02]
  exact actualCanonicalDressedRegionWordPriceBoundJan02 (G1 z).bank (G0 z).bank
    (shape z) (liftSpin spinJ) P.prices.graphNew P.prices.graphOld
    (P.graphNew z) (P.graphOld z) (Rphys z) P.prices.signNew P.prices.signOld
    (P.signNew z) (P.signOld z) (G1 z).reads (G0 z).reads (choice i z)

end
end Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
