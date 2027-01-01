import B7ActualOldAuthorSiteCoordinateCore432
import B7ActualOldAuthorPhysicalGroupHaar432
import Mathlib.MeasureTheory.Constructions.Pi

/-! Same physical gauge torus, actual finite link reindex and actual
one-edge SU2 measure transport. This is the exact author physical prior,
not a coarse push through node-link products. -/
noncomputable section
namespace B7ActualOldAuthorSiteCoordinate
open YM YM.Lattice
open XuGap.ActualFiniteSU2OverlapU01
open B7ActualOldAuthorPhysicalGroup
open MeasureTheory
variable (N:Side)
local instance : NeZero N.val:=⟨N.ne_zero⟩

abbrev TargetField := YM.Lattice.Edge (YM.Lattice.Site N)→YM.CF.SU.E

def edgeEquiv (cut:YM.Lattice.Site N) :
    Link N.val ≃ YM.Lattice.Edge (YM.Lattice.Site N) :=
  Equiv.prodCongr (siteEquiv N cut) (Equiv.refl _)

def groupMeasEquiv : Old ≃ᵐ Target where
  toEquiv := groupEquiv.toEquiv
  measurable_toFun := continuous_groupEquiv.measurable
  measurable_invFun := continuous_groupEquiv_symm.measurable

def rawGaugeEquiv (cut:YM.Lattice.Site N) :
    Config N.val ≃ᵐ TargetField N :=
  MeasurableEquiv.arrowCongr' (edgeEquiv N cut) groupMeasEquiv

def targetPrior : Measure (TargetField N) :=
  Measure.pi (fun _ : YM.Lattice.Edge (YM.Lattice.Site N)=>YM.CF.SU.group.probHaar)

theorem rawGaugeHaar (cut:YM.Lattice.Site N) :
    MeasurePreserving (rawGaugeEquiv N cut) (linkMeasure N.val) (targetPrior N) :=
  measurePreserving_arrowCongr' _ _ (edgeEquiv N cut) _ (fun _=>author_haar_forward)

theorem rawGaugeRead (cut:YM.Lattice.Site N)(U:Config N.val)(e:Link N.val) :
    rawGaugeEquiv N cut U (edgeEquiv N cut e)=groupEquiv (U e) := by
  simp [rawGaugeEquiv,MeasurableEquiv.arrowCongr',Equiv.arrowCongr',groupMeasEquiv]

end B7ActualOldAuthorSiteCoordinate
