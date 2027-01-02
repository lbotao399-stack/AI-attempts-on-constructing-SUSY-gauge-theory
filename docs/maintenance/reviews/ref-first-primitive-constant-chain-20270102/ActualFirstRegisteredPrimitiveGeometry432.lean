import ActualPhysicalRowMatrixRegistration432
import ActualOldReverseHeldTaggedEnergyReceipt432

/-! Exact registered first raw face shape facts consumed by
actualOldLocalOwnerRawMagnitudeLocalBox432. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeOwnerFineCount851 XuGap.ActualNativeFaceSelectorBall851
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
 (v:ActualPhysicalRowScalars)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
 (U Ubar:Config (N*2).val)(W:Config M.val)(Q:RegisteredBond M.val→SU2)(R:ℕ)
local notation "X" => registeredFirstInput N M h s step v cutF cutN U Ubar W Q R

theorem actualFirstRegisteredPrimitiveFaceInjective432 :
    Function.Injective (fun p:RegisteredFace(N*2).val=>(X.fx p,X.fμ p,X.fν p)) :=
  actualOldRegisteredFaceKeyInjective432 (N*2).val

theorem actualFirstRegisteredPrimitiveFaceDistance432 :
    ∀p q:RegisteredFace(N*2).val,X.df p q=faceDist (fineAnchor X) p q := by
  intro p q; rfl

end Step17Source.Occupied.HardTwo
