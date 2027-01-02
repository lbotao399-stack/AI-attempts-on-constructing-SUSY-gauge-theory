import ActualFirstNativePhysicalProductRead432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 ActualOldNativeFixedCountableShape432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
variable {I J K Read:Type}{agree:Read→Prop}
namespace ActualCountablePathReadAgreement432

def actualFirstReadRows432{A A':ActualCountableColorPath I K Read}{B B':ActualCountableColorPath J K Read}
    (h:ActualCountablePathReadAgreement432 A A' agree)(k:ActualCountablePathReadAgreement432 B B' agree):
    ActualCountablePathReadAgreement432 (A.row B) (A'.row B') agree where
  shape i j:=match i with
    | .inl p=>h.shape p j
    | .inr p=>k.shape p j
  sameLift i j p:=by cases i with
    | inl q=>exact h.sameLift q j p
    | inr q=>exact k.sameLift q j p
  sameReads i j p:=by cases i with
    | inl q=>exact h.sameReads q j p
    | inr q=>exact k.sameReads q j p
  sameWeight i j p:=by cases i with
    | inl q=>exact h.sameWeight q j p
    | inr q=>exact k.sameWeight q j p
  coefficient i j p hp:=by cases i with
    | inl q=>exact h.coefficient q j p hp
    | inr q=>exact k.coefficient q j p hp

def actualFirstReadLeft432 {A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 A.left B.left agree where
  shape i k:=h.shape (.inl i) k
  sameLift i k p:=h.sameLift (.inl i) k p
  sameReads i k p:=h.sameReads (.inl i) k p
  sameWeight i k p:=h.sameWeight (.inl i) k p
  coefficient i k p hp:=h.coefficient (.inl i) k p hp
end ActualCountablePathReadAgreement432

theorem actualFirstFromReadRows432
    {A A':ActualCountableColorPath I K Read}{B B':ActualCountableColorPath J K Read}
    (h:ActualCountablePathReadAgreement432 A A' agree)(k:ActualCountablePathReadAgreement432 B B' agree):
    fromReadAgreement (h.actualFirstReadRows432 k)=actualOldNativeRowsShape432 (fromReadAgreement h) (fromReadAgreement k):=by
  apply actualFirstFixedShape_ext432
  rfl
theorem actualFirstFromReadLeft432{A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    fromReadAgreement h.actualFirstReadLeft432=actualOldNativeLeftShape432 (fromReadAgreement h):=by
  apply actualFirstFixedShape_ext432
  rfl
theorem actualFirstFromReadRight432{A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    fromReadAgreement h.right432=actualOldNativeRightShape432 (fromReadAgreement h):=by
  apply actualFirstFixedShape_ext432
  rfl

variable {n m:ℕ}[NeZero n][NeZero m]
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF:Link n→List Read)(readC:Link m→List Read)
variable (U V:Config n)(W:Config m)(U' V':Config n)(W':Config m)
variable (hX:∀e,(∀r∈readX e,agree r)→U e=U' e)
variable (hF:∀e,(∀r∈readF e,agree r)→V e=V' e)
variable (hC:∀e,(∀r∈readC e,agree r)→W e=W' e)
local notation "Fou" => actualOldNativeOccupiedSpinFourier432 L hL .smooth

def actualFirstNativePhysicalResolventRead432(z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualOldNativeFirstPhysicalResolvent432 L hL hn cutF cutC η K a readX readF readC U V W z ζ)
      (actualOldNativeFirstPhysicalResolvent432 L hL hn cutF cutC η K a readX readF readC U' V' W' z ζ) agree:=
  actualOldNativeCompressionCountableInverseRead432
    (actualOldNativeCompressionCorrectorRead432 1 L (by decide) hL hn ζ U U' cutF readX a hX)
    (actualFirstNativePhysicalResidualRead432 L hL hn cutF cutC η K a readX readF readC U V W U' V' W' hX hF hC z ζ)
def actualFirstNativePhysicalKTRead432(z:ℂ):
    ActualCountablePathReadAgreement432
      (actualOldNativeFirstPhysicalKT432 L hL hn cutF cutC η K a readX readF readC U V W z)
      (actualOldNativeFirstPhysicalKT432 L hL hn cutF cutC η K a readX readF readC U' V' W' z) agree:=
  let hS:=actualOldNativeSmoothReadAgreement432 L hL hn U U' cutF readX a hX
  let hP:=actualOldNativeBareInitialCutColorProjectionRead432 cutF V V' readF 1 a hF
  let hB:=ActualCountablePathReadAgreement432.refl
    (ActualCountableColorPath.one:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)
  let hH:=actualOldNativeBandProjectionRead432 Fou W W' cutC η K readC L a hC
  let hZ:=actualFirstNativePhysicalResolventRead432 L hL hn cutF cutC η K a readX readF readC U V W U' V' W' hX hF hC z 0
  let hFbar:=(hP.mul ((actualOldNativeColorAFRead432 hS (star z)).mul hB).adj).mul hZ
  let hGbar:=((ActualCountablePathReadAgreement432.refl _).add (hH.scale (-1))).mul
    (actualOldNativeColorAGRead432 hS (star z)).adj |>.mul hZ
  hFbar.actualFirstReadRows432 hGbar

theorem actualFirstNativePhysicalResidualReadShape432(z ζ:ℂ):
    fromReadAgreement (actualFirstNativePhysicalResidualRead432 L hL hn cutF cutC η K a readX readF readC
      U V W U' V' W' hX hF hC z ζ)=
      actualOldNativeFirstPhysicalResidualShape432 L hL hn cutF cutC η K a readX readF readC U V W U' V' W' z z ζ ζ:=by
  apply actualFirstFixedShape_ext432
  have hh:=actualFirstNativePhysicalProductReadShape432 L hL hn cutF cutC η K a readX readF readC
    U V W U' V' W' hX hF hC z ζ
  have hs:=congrArg ActualOldNativeFixedCountableShape432.shape hh
  exact hs

theorem actualFirstNativePhysicalResolventReadShape432(z ζ:ℂ):
    fromReadAgreement (actualFirstNativePhysicalResolventRead432 L hL hn cutF cutC η K a readX readF readC
      U V W U' V' W' hX hF hC z ζ)=
      actualOldNativeFirstPhysicalResolventShape432 L hL hn cutF cutC η K a readX readF readC U V W U' V' W' z z ζ ζ:=by
  unfold actualFirstNativePhysicalResolventRead432 actualOldNativeCompressionCountableInverseRead432
    actualOldNativeFirstPhysicalResolventShape432
  first | (apply actualFirstFixedShape_ext432; rfl) | (simp only [actualFirstFromReadMul432,actualFirstFromReadSeries432,actualFirstFromReadPow432,
    actualFirstNativeCorrectorReadFixedShape432,actualFirstNativePhysicalResidualReadShape432])

theorem actualFirstNativePhysicalKTReadShape432(z:ℂ):
    fromReadAgreement (actualFirstNativePhysicalKTRead432 L hL hn cutF cutC η K a readX readF readC
      U V W U' V' W' hX hF hC z)=
      actualOldNativeFirstPhysicalKTShape432 L hL hn cutF cutC η K a readX readF readC U V W U' V' W' z z:=by
  unfold actualFirstNativePhysicalKTRead432 actualOldNativeFirstPhysicalKTShape432
    actualOldNativeColorKTShape432
  dsimp only
  first | (apply actualFirstFixedShape_ext432; rfl) | (simp only [actualFirstFromReadRows432,actualFirstFromReadMul432,actualFirstFromReadAdj432,
    actualFirstFromReadAdd432,actualFirstFromReadScale432,actualFirstFromReadRefl432,
    actualFirstFromReadAF432,actualFirstFromReadAG432,actualFirstNativeSmoothReadFixedShape432,
    actualFirstNativeBareProjectionReadFixedShape432,actualFirstNativeBandReadFixedShape432,
    actualFirstNativePhysicalResolventReadShape432])

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativePhysicalResolventRead432
#print axioms Step17Source.Occupied.Marked.actualFirstNativePhysicalKTRead432
#print axioms Step17Source.Occupied.Marked.actualFirstNativePhysicalResidualReadShape432
#print axioms Step17Source.Occupied.Marked.actualFirstNativePhysicalResolventReadShape432
#print axioms Step17Source.Occupied.Marked.actualFirstNativePhysicalKTReadShape432
