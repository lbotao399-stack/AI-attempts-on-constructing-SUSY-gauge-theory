import Step05ActualFirstRawTaggedAllChannelInput432
import ActualFirstSelectedHeldWickSource432
import ActualFirstCompoundCopy432

/-! Actual first held same-used coordinate source feeds raw
physical all-channel Q and likelihood. Distinguish raw energy
X(U(z)) from affine reference X(Ubar); determinant/affine rows
are built at copied Ubar, NOT raw moving X. Original same W and
actual Ubar copy receipt required before row construction. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
variable {N M:ℕ+}{I R P:Type}[Fintype I][DecidableEq I][Fintype R]
  [Fintype P][Nonempty P][DecidableEq P]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (L J:ℕ)(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=P))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "Box" => (Fin 4→Fin L)
local instance : Nonempty Box:=⟨fun _=>⟨0,hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→P×FrameOrder)
variable (member:Link M.val→TagB→P)(decode:Link M.val→(Fin J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "AllX" => actualFirstRawTaggedAllChannelInput432 N M L J cutN A.cut cutOut
  T hL hNM axialDecode member decode δF δQ Cn
local notation "Lik" => actualFirstRawTaggedLikelihood432 N M L J cutN
  T hL hNM axialDecode member decode δF δQ Cn

def actualFirstHeldRawTaggedInput432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(W:Config M.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(rad:ℕ)
    (z:A.used→ℝ):ActualFirstSignedChannel432→
      Input (n:=(N*2).val)(m:=M.val)(F:=RegisteredFace(N*2).val)
        (B:=RegisteredBond M.val)(C:=RegisteredFace M.val)(K:=RegisteredFirstComplement N M):=
  AllX hard soft step v (A.rawFine z) (actualNativeFieldToPaper (N*2) A.cut A.Ubar)
    (actualNativeFieldToPaper M cutOut W) a b hδ rad

/-- True same held reference Ubar for affine/determinant source.
Numerical Qbar uses same original branch on copied field with
the physical retained table; on selected strict branch this is
the actual minimizing Qbar. No fresh physical draw. -/
def actualFirstHeldCopiedTaggedInput432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(W:Config M.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(rad:ℕ):
    ActualFirstSignedChannel432→Input (n:=(N*2).val)(m:=M.val)(F:=RegisteredFace(N*2).val)
        (B:=RegisteredBond M.val)(C:=RegisteredFace M.val)(K:=RegisteredFirstComplement N M):=
  AllX hard soft step v (actualNativeFieldToPaper (N*2) A.cut A.Ubar)
    (actualNativeFieldToPaper (N*2) A.cut A.Ubar)
    (actualNativeFieldToPaper M cutOut W) a b hδ rad

def actualFirstHeldRawTaggedLikelihood432
    (a:Site M.val→TagA)(b:Link M.val→TagB)(z:A.used→ℝ):ActualReferenceTag M→ℝ:=
  Lik (A.rawFine z) a b

theorem actualFirstHeldTaggedRawMIDSame432 (z:A.used→ℝ):
    actualFirstRawMIDConfig432 N cutN (A.rawFine z)=A.rawMID cutN z:=rfl

/-- Actual copy receipt supplied by original chart constructor,
not a replacement after Gaussian window/rows generated. -/
theorem actualFirstHeldTaggedCopyBinding432 (W:Config M.val)
    (hcopy:A.Ubar=actualFirstCompoundNativeCopy432 L A.cut cutN W):
    actualNativeFieldToPaper (N*2) A.cut A.Ubar=
      actualNativeFieldToPaper (N*2) A.cut (actualFirstCompoundNativeCopy432 L A.cut cutN W):=by
  rw [hcopy]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHeldTaggedRawMIDSame432
