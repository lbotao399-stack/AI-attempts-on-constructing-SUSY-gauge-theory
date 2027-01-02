import ActualFirstHardTwoOwnerInput432
import ActualPhysicalRowMatrixRegistration432

/-! Literal fixed and moving owner seed sites depend only on registered
row shapes and once-selected label rosters, not moving chord values.
Do not infer equality of energies or selector flags. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "F" => RegisteredFace(N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
variable {H:Type}
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)

theorem actualFirstSeedSitesShapeAgreement432
    (X0 X1:H→X)(h0:H)
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset(NativeSite M.val))
    (hFine0:∀p,(X0 h0).fx p=p.1 ∧ (X0 h0).fμ p=orderedFaceAxis p.2 0 ∧
      (X0 h0).fν p=orderedFaceAxis p.2 1)
    (hFine1:∀p,(X1 h0).fx p=p.1 ∧ (X1 h0).fμ p=orderedFaceAxis p.2 0 ∧
      (X1 h0).fν p=orderedFaceAxis p.2 1)
    (hBond0:∀b,(X0 h0).bond b=b)(hBond1:∀b,(X1 h0).bond b=b):
    firstGeneratedSeedSites N M L cutF cutN X0 h0 id Sf Sn Bad =
      firstGeneratedSeedSites N M L cutF cutN X1 h0 id Sf Sn Bad := by
  funext s
  rcases s with ⟨s,hs⟩
  rcases s with p|b|y
  · obtain ⟨hx0,hi0,hj0⟩:=hFine0 p
    obtain ⟨hx1,hi1,hj1⟩:=hFine1 p
    simp [firstGeneratedSeedSites,componentFineFace,hx0,hi0,hj0,hx1,hi1,hj1]
  · simp [firstGeneratedSeedSites,physicalNoiseIncident,hBond0 b,hBond1 b]
  · rfl

end Step17Source.Occupied.HardTwo
