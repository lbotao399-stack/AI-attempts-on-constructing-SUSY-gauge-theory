import B7ActualOldSelectedAffineNativeChart432
import ActualOldOwnerAncillaryPhysicalValues432
import ActualOldReverseSignedChartOwnerGeometry432

/-! Actual old selected owner VALUES from the SAME physical held
chart and already sqrt(1/384)-weighted affine Rows. Direct
La+f and L abar+f: no second sqrt(channel weight), no second
frozen logarithm, no independent mean or active vector.
Physical raw U is the actual held rawNative on the same Used.
Source-only; actual A.rows must be the original literal
selected all-H source, not an arbitrary preweighted table. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualGeneratedComponentIntegrated851
  ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
  ActualFiniteSU2OverlapU01 NativeSchwartz ActualPhysicalWindowResidual851
  ActualSelectedGramWindowBinding851 ActualNativeFaceSelectorBall851 ActualOwnerNativeAnchorAffineBind851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "R" => ActualOldAllChannelInputRow432 N M
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
variable (A0:ActualOrdinaryHeldPhysicalCoordinates N I R)

/-- The actual weighted affine row at current active a=abar+gZ.
The native held completion is exactly the one already used by
rawNative; inactive/tree/frozen slots have zero in this vector,
and the frozen contribution is in the already weighted f. -/
def actualOldReverseHeldWeightedAffineCurrent432
    (z:A0.used→ℝ)(h:H)(p:InputRow F B):ℝ:=
  (∑q:Link N.val×Fin 3,A0.rows.L (h,p) q*
    actualHeldCoordinate A0.w A0.rows (Real.sqrt A0.y)⁻¹
      (actualHeldCompletion A0.used z A0.unused) q)+A0.rows.f (h,p)

/-- Same exact weighted row at the actual own-window mean.
Set the active standardized displacement to zero, not frozen
field or row f to zero. -/
def actualOldReverseHeldWeightedAffineMean432(h:H)(p:InputRow F B):ℝ:=
  (∑q:Link N.val×Fin 3,A0.rows.L (h,p) q*
    actualHeldCoordinate A0.w A0.rows 0 (fun _=>0) q)+A0.rows.f (h,p)

theorem actualOldReverseHeldWeightedAffineCurrentAt432
    (z:A0.used→ℝ)(i:I):
    actualHeldCoordinate A0.w A0.rows (Real.sqrt A0.y)⁻¹
      (actualHeldCompletion A0.used z A0.unused) (A0.w.loc i)=
    A0.w.mean A0.rows i+(Real.sqrt A0.y)⁻¹*actualHeldCompletion A0.used z A0.unused i:=
  actualHeldCoordinate_at A0.w A0.rows _ _ i

theorem actualOldReverseHeldWeightedAffineMeanAt432(i:I):
    actualHeldCoordinate A0.w A0.rows 0 (fun _=>0) (A0.w.loc i)=
      A0.w.mean A0.rows i:=by rw [actualHeldCoordinate_at]; ring

/-- Proof-only conversion for the original annular lemma, which
takes UNWEIGHTED physical affine residuals before its explicit
sqrt channel weight. The direct numerical current/mean stay as
L a+f, with no additional multiplication. Division here is by
the FIXED strictly positive sqrt(1/384), never a physical factor. -/
theorem actualOldReverseAlreadyWeightedAffineReceipt432
    (v:InputRow F B→ℝ):
    weightedPhysicalAffine (1/384:ℝ)
      (fun p i a=>v (.inl (p,i,a))/Real.sqrt (1/384:ℝ))
      (fun b a=>v (.inr (b,a))/Real.sqrt (1/384:ℝ))=v:=by
  funext p
  have hs:Real.sqrt (1/384:ℝ)≠0:=ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  cases p with
  | inl q=>simp [weightedPhysicalAffine,hs] <;> field_simp
  | inr q=>simp [weightedPhysicalAffine,hs] <;> field_simp

/-- The true same midpoint window at every physical color
coordinate, including inactive identity positions, for the
determinant pair. On the active subset it is exactly A0.w.patch
when A0 is the literal native selected held chart. -/
def actualOldReversePhysicalAllWindows432(L:ℕ)(r:ℝ):
    NativeWindowRoster (Link N.val×Fin 3) where
  patch q:=actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 L r) q.1
  center q:=by simp [actualOldOrdinaryMidpointWindow432,nativeSupSelf]

variable {S:Type*}{TagA TagB Box:Type*}[Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box]

/-- Literal owner values for one actual old held chart. The row
geometry is the corrected signed chart geometry; this numeric
source reads the original weighted selected affine rows
directly, and the raw predictor likelihood reads A0.rawNative
itself, not an independent raw field or a repaired column.
Use the literal identity channel for physical profile values. -/
def actualOldReverseHeldWeightedOwnerValues432
    (X:(A0.used→ℝ)→H→Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
    (j0:ℝ)(β:ℂ)
    (Aflat:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)
    (L:ℕ)(r:ℝ)
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
    (covered:Site N.val→Bool)(bad:(A0.used→ℝ)→Site N.val→Bool)
    (active:Link N.val→Bool)(rlink:(A0.used→ℝ)→Link N.val→ℝ)
    (JN:ℕ)
    (siteOK:S→Config N.val→Site M.val→Prop)(eligible:S→Config N.val→Site M.val→TagA→Prop)
    (bondOK:S→Config N.val→(Site M.val→TagA)→Link M.val→Prop)
    (decode:Link M.val→(Fin JN→Box)→TagB)
    (x:((A0.used→ℝ)→S))(a:Site M.val→TagA)(b:Link M.val→TagB):
    ActualOwnerValues (Z:=A0.used→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)(A:=InputRow F B)
      (H:=H)(De:=Link N.val)(Tag:=ActualOldReverseLikelihoodKey432 M.val)
      (Pr:=ActualOldOwnerProfileKey432 F B N.val):=
  { rows:=fun z h=>(X z h).eval,
    cur:=actualOldReverseHeldWeightedAffineCurrent432 A0,
    mean:=fun _=>actualOldReverseHeldWeightedAffineMean432 A0,
    sg:=fun _=>actualOwnerComplexChartSg432 j0 β,
    detLog:=fun _ e=>((-actualFirstPhysicalDeterminantNegativeLog432
      (fullSelectedGram A0.w A0.rows) Aflat (actualOldReversePhysicalAllWindows432 L r)
        (actualOldReversePhysicalAllWindows432 L r) (.localPair e):ℝ):ℂ),
    profile:=fun z=>actualOldOwnerProfileValue432 (X z actualFirstIdentityChannel432) χ rho δ W cchart Sf Sn
      covered (bad z) active (rlink z),
    likelihood:=fun z=>actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode (x z) (A0.rawNative z) a b }

end
end Step17Source.Occupied.Marked
