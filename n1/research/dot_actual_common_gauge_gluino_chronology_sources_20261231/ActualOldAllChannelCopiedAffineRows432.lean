import ActualOldCopiedAffinePhysicalRows432
import B7ActualOldOrdinarySharedReferenceTable432

/-! All actual old ordinary Eq.(10.15) affine coefficients in common
positive physical link/color coordinates. Each signed row uses the
same copied V and actual shared-site protected table, not an arbitrary
independent numerical dQ. The copied-field adjoint pullback is exactly
one signed physical coordinate transform. Stack all 384 channels with
sqrt(1/384) once. Requires the corrected actual T module upstream.
No claim of branch verification or native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPredictorTrueMean851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432

/-- Literal physical stored signed pull, for either native grid. -/
def actualOldOrdinarySignedNativeField432 (N:ℕ+)(cut:Paper.Lattice N)
    (U:Config N.val)(h:H):Config N.val:=
  sourceConfig N cut (actualFirstSignedMidPullFieldAt432 N h (cut+1)
    (actualNativeFieldToPaper N cut U))

abbrev ActualOldAllChannelInputRow432 (N M:ℕ+):=
  H×InputRow (RegisteredFace N.val)(RegisteredBond M.val)

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)

/-- One actual literal old copied Input in channel h, including the
actual corrected old history M/N and true physical Qbar reindex. -/
def actualOldAllChannelCopiedInput432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(W:Config M.val)(cutC:Paper.Lattice M)
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)(cut:ℕ)(h:H):
    Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
      (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val):=
  let Ubar:=actualOldOrdinarySignedCopyNative432 step cutF V h
  registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v Ubar Ubar
    (actualOldOrdinarySignedNativeField432 M cutC W h)
    (actualOldOrdinarySignedNativeField432 M cutC (T.physicalPredictor hnz) h) cut

/-- Actual fine curvature dF in the signed channel, pulled back to
one common stored positive physical raw coordinate. -/
def actualOldAllChannelPhysicalDF432 (h:H)(f:RegisteredFace N.val)(c:Fin 3)
    (q:Link N.val×Fin 3):ℝ:=
  actualOldOrdinaryPhysicalColumn432 (actualOldOrdinaryCopiedField432 N step.L V)
    cutF h (fun j=>actualNativeCurvatureJet
      (actualOldOrdinarySignedCopyNative432 step cutF V h) f.1
      (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) j.1 j.2 c) q

/-- Complete actual affine coefficient, one copy of sqrt channel
weight, actual ell secondary row and actual right-triv copied dQ. -/
def actualOldAllChannelRawL432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(W:Config M.val)(cutC:Paper.Lattice M)
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)(cut:ℕ)
    (a:ActualOldAllChannelInputRow432 N M)(q:ActualOldFineCol432 N.val):ℝ:=
  let X:=actualOldAllChannelCopiedInput432 T steps row v W cutC hnz cut a.1
  Real.sqrt (1/384:ℝ) * match a.2 with
  | .inl (f,i,c)=>if i=0 then Real.sqrt row.cdfine*actualOldAllChannelPhysicalDF432 (V:=V)
        (step:=step) (cutF:=cutF) a.1 f c q
      else ∑ u:RegisteredFace N.val×Fin 3,X.ell (f,c) u*
        actualOldAllChannelPhysicalDF432 (V:=V) (step:=step) (cutF:=cutF) a.1 u.1 u.2 q
  | .inr (b,c)=>-Real.sqrt step.κ*T.physicalDQ a.1 b c q

/-- Same copied channel offsets from the actual complete physical
rows, with original v/noise pull subtraction. -/
def actualOldAllChannelRawOffset432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(W:Config M.val)(cutC:Paper.Lattice M)
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)(cut:ℕ)
    (a:ActualOldAllChannelInputRow432 N M):ℝ:=
  let D:=(actualOldAllChannelCopiedInput432 T steps row v W cutC hnz cut a.1).eval
  Real.sqrt (1/384:ℝ) * match a.2 with
  | .inl f=>D.fine f-pull D (.inl f)
  | .inr b=>D.noise b-pull D (.inr b)

/-- Actual component-parent selection remains fixed; outer packed
mask supplies complete numerical and test support. Frozen input
is the genuine full original physical logarithmic coordinate tuple. -/
def actualOldAllChannelSelectedAffineRows432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(W:Config M.val)(cutC:Paper.Lattice M)
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)(cut:ℕ)
    (sf:H→RegisteredFace N.val→Bool)(sb:H→RegisteredBond M.val→Bool)
    (frozenVec:ActualOldFineCol432 N.val→ℝ):
    XuGap.Sprint19.Rows (ActualOldFineCol432 N.val)(ActualOldAllChannelInputRow432 N M) where
  L a q:=if (match a.2 with | .inl (f,_,_)=>sf a.1 f | .inr (b,_)=>sb a.1 b) then
    actualOldAllChannelRawL432 T steps row v W cutC hnz cut a q else 0
  f a:=if (match a.2 with | .inl (f,_,_)=>sf a.1 f | .inr (b,_)=>sb a.1 b) then
    actualOldAllChannelRawOffset432 T steps row v W cutC hnz cut a+
      ∑ q,actualOldAllChannelRawL432 T steps row v W cutC hnz cut a q*frozenVec q else 0

end Step17Source.Occupied.Marked
