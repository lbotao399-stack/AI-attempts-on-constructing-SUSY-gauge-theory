import ActualOldNativeInstalledOwnerSourceHaarRegroup432
import ActualOldNativeGaussianOwnerTiltedScalar432
import ActualOldNativeMandatoryRawAffineSplit432
/-! Full original mandatory source: exactly one normalized active
Pauli Haar ratio is extracted from the physical owner/background
product, and rho plus every other actual factor stays in the
pre-Haar source. The same full original energy, determinant, tags,
and frozen factors are retained. No second Haar density. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.NativeSchwartz XuGap.ActualSelectedEnergyRoster851 XuGap.ActualGeneratedMandatorySplit851
 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualFiniteSU2OverlapU01
 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualGeneratedAffineMask851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]
local instance b1MandatorySourceTiltMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {F B C K A H Seed:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H][Fintype Seed]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq K]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(L:ℕ)
 (sites:Seed→Finset (NativeSite m))(r:ℝ)(tree:Link n→Bool)
 (fine:H→F→NativeSite m)(noise:H→B→NativeSite m)(coarse:H→C→NativeSite m)
 (compl:H→K→NativeSite m)(affine:H→A→NativeSite m)
 (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β sg:ℂ)
 (covered bad:XuGap.ActualFiniteSU2OverlapU01.Site n→Bool)(χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
 (rlink:Link n→ℝ)(detLog:Link n→ℂ)(likelihood:ActualOldNativeReverseLikelihoodKey432 m→ℝ)
local instance b1MandatorySourceTiltOwnerFin:Fintype (originalFullSeedComponent851 sites r):=Fintype.ofFinite _
local instance b1MandatorySourceTiltOwnerEq:DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
local notation "PrTy"=>ActualOldNativeOwnerProfileKey432 F B n
local notation "TagTy"=>ActualOldNativeReverseLikelihoodKey432 m
local notation "Key"=>(XuGap.ActualGeneratedMandatorySplit851.PhysicalMandatory (F := F) (B := B) (C := C) (K0 := K) (De := Link n) (Tag := TagTy) (Pr := PrTy) selected)
local notation "frozen"=>(Finset.univ:Finset (Link n)).filter (fun e=>actualFrozenLink sites L r tree e=true)
local notation "fsite"=>fun e:Link n=>nativeCenteredParent (m:=m) L e.1
local notation "active"=>actualActiveLink sites L r tree
local notation "profile"=>actualOldNativeOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink
local notation "preprofile"=>actualOldNativeOwnerPreHaarProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink
local notation "kindPr"=>(fun k:PrTy=>actualOldNativeOwnerProfileKind432 k)
local notation "anchorsDe"=>actualOldNativeDetPhysicalAnchors432 (m:=m) L
local notation "anchorsTag"=>actualOldNativeReverseLikelihoodAnchors432 (m:=m)
local notation "anchorsPr"=>actualOldNativeOwnerProfileAnchors432 X L covered active
local notation "kind"=>(XuGap.ActualGeneratedMandatorySplit851.physicalMandatoryKind (F := F) (B := B) (C := C) (K0 := K) (De := Link n) (Tag := TagTy) (Pr := PrTy) selected kindPr)
local notation "anchor"=>energyAnchor fine noise coarse compl affine
local notation "anchors"=>physicalMandatoryAnchors selected anchor anchorsDe anchorsTag anchorsPr
local notation "value"=>physicalMandatoryValue D w selected cur mean β detLog likelihood profile
local notation "prevalue"=>physicalMandatoryValue D w selected cur mean β detLog likelihood preprofile
local notation "ownerFactor"=>fun o=>actualOldNativeInstalledOwnerFactor432 sites r o fine noise coarse compl affine D w
 selected cur mean β frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile

/-- Exact original typed owner reentry specialized to the signed tilted
raw Haar scalar. Only exact scalar equalities of the literal bare
source, installed determinant product, frozen factor and one original
Haar product are consumed here; physical registration separate. -/
theorem actualOldNativeInstalledOwnerTiltedSource432(hn:n=L*m)(hr:1≤r)
    (part base bare haar sgPow:ℂ)(Floc Ftotal:ℝ)
    (hPart:part=base*sgPow*Complex.exp (-(Ftotal:ℂ)))
    (hBare:bare=Complex.exp (-β*(actualOldNativeMandatoryRawAction432 D w:ℂ))*
      (∏l:TagTy,(likelihood l:ℂ))*(∏l:PrTy,preprofile l))
    (hDet:(∏e:Link n,Complex.exp (detLog e))=Complex.exp (-(Floc:ℂ)))
    (hFro:(∏_e∈frozen,sg⁻¹)=sgPow)
    (hHaar:(∏e:Link n,if active e then (actualOldNativeOwnerHaarSincRatio432 (rlink e):ℂ) else 1)=haar):
    let dAff:=actualOldNativeMandatoryAffineAction432 selected cur-actualOldNativeMandatoryAffineAction432 selected mean
    part*(Complex.exp (β*(dAff:ℂ))*haar*bare)=base*
      actualOldNativeInstalledOwnerSourceTotal432 X L sites r tree fine noise coarse compl affine D w selected cur mean β sg
        covered bad χ rho δ W cchart Sf Sn rlink detLog likelihood*Complex.exp (-((Ftotal-Floc:ℝ):ℂ)):=by
  intro dAff
  apply Step17Source.Occupied.Marked.actualOldNativeGaussianOwnerTiltedScalar432 base part bare haar sgPow _ β dAff Floc Ftotal hPart
  rw [actualOldNativeInstalledOwnerSourceHaarRegroup432 X L sites r tree fine noise coarse compl affine D w selected cur mean β sg
    covered bad χ rho δ W cchart Sf Sn rlink detLog likelihood hn hr,←hBare,hDet,hFro,hHaar]
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeInstalledOwnerTiltedSource432
