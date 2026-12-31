import Step05ActualFirstHeldRegularPhysicalRoster432
import Step05ActualFirstSignedOwnerNoInner432

/-! Physical original first mandatory G with the exact five-case Pr
roster, full original frozen chart, original true compound selected
potential masks. Geometry built from the fixed registered structural
X fields before graph selection, not from current value-dependent flags. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz
variable {N M:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace(N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "R" => AffineSlot F B H
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (L:ℕ)(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (X0:H→X)(Sf:Finset F)(Sn:Finset B)(Bad:Finset(NativeSite M.val))
local notation "Sites" => firstGeneratedSeedSites N M L A.cut cutN X0 actualFirstIdentityChannel432 id Sf Sn Bad
local notation "regular" => actualFirstHeldRegularPhysicalRoster432 A

def actualFirstHeldFrozenPhysicalRoster432:Finset (FineLink N):=
  (Finset.univ.filter (fun e:Link (N*2).val=>A.frozen e=true)).image
    (fun e=>(siteEquiv (N*2) A.cut e.1,e.2))

def actualFirstHeldMandatoryPhysicalGeometry432
    (r:ℝ)(tree:FineLink N→Bool)
    (potF:H→F→Finset(FineLink N))(potB:H→B→Finset(FineLink N)):
    ActualOwnerGeometry (Y:=NativeSite M.val)(Seed:=actualChosenSeeds Sf Sn Bad)
      (F:=F)(B:=B)(C:=C)(K:=K)(A:=InputRow F B)(H:=H)
      (Fr:=FineLink N)(De:=FineLink N)(Tag:=ActualReferenceTag M)
      (Pr:=ActualFirstOriginalPhysicalPr432 N F B regular) :=
  actualFirstSignedPhysicalOwnerGeometry432 N M L A.cut cutN cutOut X0 Sf Sn Bad r
    (fun h=>actualCompoundSelectedRow N M L Sites cutN r tree (potF h))
    (fun h=>actualCompoundSelectedRow N M L Sites cutN r tree (potB h))
    (actualFirstHeldFrozenPhysicalRoster432 A)
    (actualFirstOriginalPrAnchors432 N M L (X0 actualFirstIdentityChannel432)
      A.cut cutN regular)
    (actualFirstOriginalPrKind432 N regular)

end Step17Source.Occupied.HardTwo
