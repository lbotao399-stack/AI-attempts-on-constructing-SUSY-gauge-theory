import ActualFirstNativePrimitiveReadFixedShapeBridge432
/-! Exact first physical corrected compression read certificate.
Same actual S/P0/H and zero-wave full flat product; canonical
read-shape compatibility from original shape composition, no
independent hFlat. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 ActualOldNativeFixedCountableShape432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}{agree:Read→Prop}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF:Link n→List Read)(readC:Link m→List Read)
variable (U V:Config n)(W:Config m)(U' V':Config n)(W':Config m)
variable (hX:∀e,(∀r∈readX e,agree r)→U e=U' e)
variable (hF:∀e,(∀r∈readF e,agree r)→V e=V' e)
variable (hC:∀e,(∀r∈readC e,agree r)→W e=W' e)
local notation "Fou" => actualOldNativeOccupiedSpinFourier432 L hL .smooth
local notation "Product" => actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC
local notation "ProductShape" => actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC

def actualFirstNativePhysicalProductRead432(z ζ:ℂ):
    ActualCountablePathReadAgreement432 (Product U V W z ζ) (Product U' V' W' z ζ) agree :=
  let hS:=actualOldNativeSmoothReadAgreement432 L hL hn U U' cutF readX a hX
  let hP:=actualOldNativeBareInitialCutColorProjectionRead432 cutF V V' readF 1 a hF
  let hB:=ActualCountablePathReadAgreement432.refl
    (ActualCountableColorPath.one:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)
  let hH:=actualOldNativeBandProjectionRead432 Fou W W' cutC η K readC L a hC
  let hA:=actualOldNativeCompressionCorrectorRead432 1 L (by decide) hL hn ζ U U' cutF readX a hX
  ((actualOldNativeColorGramRead432 hS hP hB hH z).add
    ((ActualCountablePathReadAgreement432.refl _).scale (-ζ))).mul hA

/-- Read registration agrees with canonical original shape;
the four literal leaf agreement shapes are fixed by prior bridge. -/
theorem actualFirstNativePhysicalProductReadShape432(z ζ:ℂ):
    fromReadAgreement (actualFirstNativePhysicalProductRead432 L hL hn cutF cutC η K a readX readF readC
      U V W U' V' W' hX hF hC z ζ)=ProductShape U V W U' V' W' z z ζ ζ:=by
  unfold actualFirstNativePhysicalProductRead432 actualOldNativeFirstPhysicalProductShape432
  dsimp only
  unfold actualOldNativeFirstPhysicalProduct432 actualOldNativeCompressionProduct432 actualOldNativeColorGram432
    actualOldNativeCompressionProductShape432 actualOldNativeColorGramRead432 actualOldNativeGramShape432
  first | (apply actualFirstFixedShape_ext432; rfl) | (rw [actualFirstFromReadMul432]; simp only [id_eq,actualFirstFromReadAdd432,actualFirstFromReadMul432,actualFirstFromReadScale432,
    actualFirstFromReadRefl432,actualFirstFromReadAdj432,
    actualFirstNativeSmoothReadFixedShape432,actualFirstNativeBareProjectionReadFixedShape432,
    actualFirstNativeBandReadFixedShape432,actualFirstNativeCorrectorReadFixedShape432,
    actualFirstFromReadAF432,actualFirstFromReadAG432])


/-- Canonical SAME flat product at zero wave, exact composition of
actual original two physical shape maps. No hFlat callback. -/
def actualFirstNativePhysicalResidualRead432(z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC U V W z ζ)
      (actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC U' V' W' z ζ) agree:=by
  let F:=actualOldNativeCompressionRawFlatFromShape432
    (ProductShape U V W (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ)
  let G:=actualOldNativeCompressionRawFlatFromShape432
    (ProductShape U' V' W' (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ)
  let h:=actualFirstNativePhysicalProductRead432 L hL hn cutF cutC η K a readX readF readC
    U V W U' V' W' hX hF hC z ζ
  have hh:=actualFirstNativePhysicalProductReadShape432 L hL hn cutF cutC η K a readX readF readC
    U V W U' V' W' hX hF hC z ζ
  have hcomp:=actualOldNativeFirstPhysicalProductShapeComp432 L hL hn cutF cutC η K a readX readF readC
    U V W U' V' W' (fun _=>1) (fun _=>1) (fun _=>1) z z 0 ζ ζ ζ
  have hFlat:∀i j p,F.flat.coeff i j (F.shape i j p)=
      G.flat.coeff i j (G.shape i j (h.shape i j p)):=by
    intro i j p
    have he:=hcomp i j p
    rw [←hh] at he
    change G.shape i j (h.shape i j p)=F.shape i j p at he
    rw [he]
    rfl
  exact actualOldNativeCompressionGroupedResidualRead432 F G h hFlat L hL hn U U' readX a hX
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativePhysicalProductRead432
#print axioms Step17Source.Occupied.Marked.actualFirstNativePhysicalProductReadShape432
#print axioms Step17Source.Occupied.Marked.actualFirstNativePhysicalResidualRead432
