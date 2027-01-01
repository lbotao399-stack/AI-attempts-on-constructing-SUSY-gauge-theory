import Step05ActualFirstHeldMandatoryAffineValue432
import Step05ActualFirstHeldRawTaggedPhysicalBank432
import Step05ActualFirstTrueSignedOwnerGeometry432
import ActualFirstHeldDeterminantPhysicalBank432

/-! Actual V0 for original generated mandatory inputs, from the same
first held physical raw/copy bank. Typed binding of determinant's
copied X is explicit; matching original chart rows/windows and Pr
profile callback are the remaining upstream physical receipts. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators
variable {N M:ℕ+}{I Seed Pr:Type}
  [Fintype I][DecidableEq I][Fintype Seed][Fintype Pr]
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "R" => AffineSlot F B H
variable (A : ActualFirstHeldPhysicalCoordinates N I R)
variable (L:ℕ)
local notation "Z" => (A.used → ℝ)
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)

def actualFirstHeldMandatoryValues432
    (rawX:Z→H→X)
    (D:ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)(H:=H)(Z:=Z))
    (sg:ℂ)(tag:Z→ActualReferenceTag M→ℝ)(profile:Z→Pr→ℂ):
    ActualOwnerValues (Z:=Z)(F:=F)(B:=B)(C:=C)(K:=K)
      (A:=InputRow F B)(H:=H)(De:=FineLink N)
      (Tag:=ActualReferenceTag M)(Pr:=Pr) where
  rows z h := (rawX z h).eval
  cur z h p := actualFirstHeldAffineCurrent432 A z (h,p)
  mean _ h p := actualFirstHeldAffineMean432 A (h,p)
  sg _ := sg
  detLog z e := -(actualFirstHeldDeterminantValue432 N M L D z (.localPair e):ℂ)
  likelihood := tag
  profile := profile

theorem actualFirstHeldMandatoryValues_mean432
    (rawX:Z→H→X)
    (D:ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)(H:=H)(Z:=Z))
    (sg:ℂ)(tag:Z→ActualReferenceTag M→ℝ)(profile:Z→Pr→ℂ)
    (z z':Z)(h:H)(p:InputRow F B):
    (actualFirstHeldMandatoryValues432 A L rawX D sg tag profile).mean z h p =
      (actualFirstHeldMandatoryValues432 A L rawX D sg tag profile).mean z' h p := rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldMandatoryValues_mean432
