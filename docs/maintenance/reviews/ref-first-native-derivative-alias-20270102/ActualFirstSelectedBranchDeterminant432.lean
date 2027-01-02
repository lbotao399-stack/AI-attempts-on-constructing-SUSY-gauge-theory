import ActualFirstAllChannelMeasuredAffineTable432
import Step05ActualFirstHeldCopiedDeterminant432
import ActualCompoundSelectedRowsWindows432

/-! Literal selected determinant/row producer with the actual copied
tagged Input (including failures outside selected branches).
No global hUnit for all unselected rough normalized means. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
variable (N M:ℕ+)
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {I Seed Z:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {cutN centerMID:Paper.Lattice N}{Ucopy:Paper.GaugeField(N*2)}
variable (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN centerMID Ucopy)
variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(v:ActualPhysicalRowScalars)
variable (cutFine:Paper.Lattice(N*2))(cutOut centerOut:Paper.Lattice M)(R:ℕ)
variable (sites:Seed→Finset(NativeSite M.val))(r:ℝ)(radius:ℕ)(tree:FineLink N→Bool)
variable (frozen:FineCol N→ℝ)(XC:H→X)
local notation "FC" => actualFirstSignedDF432 N M cutFine centerMID Ucopy XC
local notation "QC" => actualFirstSignedDQ432 N M centerMID Ucopy (actualFirstMeasuredReferenceDQ432 N M T)
local notation "PF" => actualFirstSignedFineParentPotential432 N cutFine centerMID R
local notation "PB" => actualFirstSignedNoiseParentPotential432 N M centerMID (actualFirstMeasuredReferencePotentialB432 N M T)
local notation "X0" => actualFirstSignedCopiedInput432 N M hard soft step v cutFine cutN cutOut centerMID centerOut
    (Paper.trivialField(N*2)) (Paper.trivialField M) (Paper.trivialField M) R
local notation "F0" => actualFirstSignedDF432 N M cutFine centerMID (Paper.trivialField(N*2)) X0
local notation "Q0" => actualFirstSignedDQ432 N M centerMID (Paper.trivialField(N*2))
    (actualFirstMeasuredFlatReferenceDQ432 N M T)

/-- XC is the actual tagged copied bank of the original held chart,
with U=Ubar and both copied M arguments. Its Q is the real selected
branch on each bond, including fallback. The analytic measured QC is
only consumed on the exact original selected parent, already guarded.
Flat denominator has same T patch/root/member/order with z=0. -/
def actualFirstSelectedBranchDeterminant432 :
    ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)(H:=H)(Z:=Z):=
  actualFirstHeldCopiedDeterminant432 N M sites cutN r radius tree frozen XC FC QC PF PB X0 F0 Q0 PF PB

/-- Same actual physical rows as determinant's selected bank. No
separate measured globally normalized noise value is supplied. -/
def actualFirstSelectedBranchRows432 : Rows (FineCol N) (AffineSlot F B H):=
  compoundSelectedRows N M step.L sites cutN r tree frozen XC (fun _=>1/384) FC QC
    (fun h=>actualCompoundSelectedRow N M step.L sites cutN r tree (PF h))
    (fun h=>actualCompoundSelectedRow N M step.L sites cutN r tree (PB h))

theorem actualFirstSelectedBranchRowsNoiseInactive432
    (h:H)(b:B)(c:Fin 3)(q:FineCol N)
    (h0:actualCompoundSelectedRow N M step.L sites cutN r tree (PB h) b=false):
    (actualFirstSelectedBranchRows432 N M T cutFine R sites r tree frozen XC).L (h,.inr (b,c)) q=0 ∧
    (actualFirstSelectedBranchRows432 N M T cutFine R sites r tree frozen XC).f (h,.inr (b,c))=0:=by
  simp [actualFirstSelectedBranchRows432,compoundSelectedRows,actualAffineRowSelected,h0]

end Step17Source.Occupied.HardTwo
