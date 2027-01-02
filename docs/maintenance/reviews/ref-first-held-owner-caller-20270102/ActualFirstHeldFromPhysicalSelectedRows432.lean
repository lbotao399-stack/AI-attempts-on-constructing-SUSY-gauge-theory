import Step05ActualFirstCompoundWindowsNativeReindex432
import Step05ActualFirstFrozenAffineMeanCovariance432

/-! Source candidate: choose the original compound mask/window/row
constructor once, then use its exact native held transport. The
dF/dQ arguments must be the actual copied physical derivative
banks; this constructor does not establish that analytic receipt. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "F" => RegisteredFace(N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "H" => ActualFirstSignedChannel432
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
variable (X0:H→X)(Sf:Finset F)(Sn:Finset B)(Bad:Finset(NativeSite M.val))
local notation "Sites" => firstGeneratedSeedSites N M L cutF cutN X0 actualFirstIdentityChannel432 id Sf Sn Bad
variable (r:ℝ)(tree:FineLink N→Bool)
local notation "I" => ActiveCol N M L Sites cutN r tree
local notation "R" => AffineSlot F B H
variable (W:Config M.val)(UF:Config (N*2).val)(aCap:ℝ)(χ:ℝ→ℝ)
variable (dF:H→F→Fin 3→FineCol N→ℝ)(dQ:H→B→Fin 3→FineCol N→ℝ)
variable (potF:H→F→Finset(FineLink N))(potB:H→B→Finset(FineLink N))
local notation "sf" => fun h=>actualCompoundSelectedRow N M L Sites cutN r tree (potF h)
local notation "sb" => fun h=>actualCompoundSelectedRow N M L Sites cutN r tree (potB h)
local notation "radius" => Nat.floor ((L:ℝ)*r/5)
local notation "physicalWindows" => compoundWindows N M L Sites cutN r tree radius
local notation "physicalRows" => compoundSelectedRows N M L Sites cutN r tree
  (actualFirstFrozenPhysicalVector432 N cutF UF (actualFirstCompoundNativeCopy432 L cutF cutN W) aCap χ)
  X0 (fun _=>1/384) dF dQ sf sb

def actualFirstHeldFromPhysicalSelectedRows432
    (used:Finset I)(unused:I→ℝ)(y:ℝ)(hy:0<y):
    ActualFirstHeldPhysicalCoordinates N I R :=
  actualFirstNativeHeldFromRegistered432 L cutF cutN W physicalWindows physicalRows used UF
    (fun e=>actualCompoundFrozenLink N M L Sites cutN r tree
      (siteEquiv (N*2) cutF e.1,e.2)) unused y hy

theorem actualFirstHeldFromPhysicalSelectedRows_frozen432
    (used:Finset I)(unused:I→ℝ)(y:ℝ)(hy:0<y)(e:Link (N*2).val):
    (actualFirstHeldFromPhysicalSelectedRows432 N M L cutF cutN X0 Sf Sn Bad
      r tree W UF aCap χ dF dQ potF potB used unused y hy).frozen e =
    actualCompoundFrozenLink N M L Sites cutN r tree (siteEquiv (N*2) cutF e.1,e.2) := rfl

end Step17Source.Occupied.HardTwo
