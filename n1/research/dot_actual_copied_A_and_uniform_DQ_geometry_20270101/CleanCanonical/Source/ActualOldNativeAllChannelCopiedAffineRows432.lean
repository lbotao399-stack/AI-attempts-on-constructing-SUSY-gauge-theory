import ActualOldNativeSignedAffineCoordinates432
import ActualOldNativeSameBorelSelectedDQReentry432
import ActualOldNativePhysicalRowReadSupport432
import ActualOldBareHistoryDefinitionCore432
import ActualOldRegisteredOrdinaryInputCoreUnified432

/-! Native literal formula of the original old copied-field all-channel
affine producer. Same old corrected history, same registeredOrdinaryInput,
same Ubar, one weight √(1/384), actual physical signed column pull, original
right-trivial DQ, original pulled offset and frozen coordinate fold.
The signed geometry per h is an explicit original registration input.
The exact old Paper source-coimport/reindex remains separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
abbrev ActualOldNativeAllChannelInputRow432(N M:ℕ+):=H×InputRow (RegisteredFace N.val) (Link M.val)

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
def actualOldNativeAffineChosenTable432(h:H):ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I):=
  actualOldNativeSameBorelSharedTable432 (hNM:=hNM) (T h) (Us h)
def actualOldNativeAffineChosenBond432(h:H)(e:Link M.val):
    ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J:=
  actualFirstSharedSiteBondRecord432 N M step.L step.J
    (actualOldNativeAffineChosenTable432 (hNM:=hNM) T V h) step.hL hNM e

def actualOldNativeAllChannelPhysicalDF432(h:H)(f:RegisteredFace N.val)(c:Fin 3)(q:ActualOldDirectCol432 N):ℝ:=
  actualOldNativeAffinePhysicalColumn432 Ubar h
    (fun j=>actualNativeCurvatureJet (Us h) f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) j.1 j.2 c) q

def actualOldNativeAllChannelPhysicalDQ432(h:H)(e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N):ℝ:=
  actualOldNativeAffinePhysicalColumn432 Ubar h
    (actualOldDirectReferenceDQValue432 N (Us h)
      (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e) c) q

variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(W:Config M.val)(cut:ℕ)

/-- Full corrected old-history physical six-row input with one actual
copied raw predictor; no independent Q input. Signed covariance/geometry
receipt for the rest of H must identify this with original signed table. -/
def actualOldNativeAllChannelCopiedInput432(h:H):
    Input (n:=N.val) (m:=M.val) (F:=RegisteredFace N.val) (B:=RegisteredBond M.val)
      (C:=RegisteredFace M.val) (K:=RegisteredComplement M.val):=
  registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v (Us h) (Us h)
    (actualOldNativeAffineSignedField432 W h) (actualOldNativeAffineSignedField432 Qbar h) cut

local notation "X" h=>actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut h

def actualOldNativeAllChannelRawL432
    (r:ActualOldNativeAllChannelInputRow432 N M)(q:ActualOldDirectCol432 N):ℝ:=
  Real.sqrt (1/384:ℝ) * match r.2 with
  | .inl (f,i,c)=>if i=0 then Real.sqrt row.cdfine*actualOldNativeAllChannelPhysicalDF432 (step:=step) V r.1 f c q
      else ∑ u:RegisteredFace N.val×Fin 3,(X r.1).ell (f,c) u*
        actualOldNativeAllChannelPhysicalDF432 (step:=step) V r.1 u.1 u.2 q
  | .inr (e,c)=>-Real.sqrt step.κ*actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V r.1 e c q

def actualOldNativeAllChannelRawOffset432(r:ActualOldNativeAllChannelInputRow432 N M):ℝ:=
  let D:=(X r.1).eval
  Real.sqrt (1/384:ℝ) * match r.2 with
  | .inl f=>D.fine f-pull D (.inl f)
  | .inr e=>D.noise e-pull D (.inr e)

variable (sf:H→RegisteredFace N.val→Bool)(sb:H→RegisteredBond M.val→Bool)
  (frozenVec:ActualOldDirectCol432 N→ℝ)

def actualOldNativeAllChannelSelectedAffineRows432:
    XuGap.Sprint19.Rows (ActualOldDirectCol432 N) (ActualOldNativeAllChannelInputRow432 N M) where
  L r q:=if (match r.2 with | .inl (f,_,_)=>sf r.1 f | .inr (e,_)=>sb r.1 e) then
    actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut r q
    else 0
  f r:=if (match r.2 with | .inl (f,_,_)=>sf r.1 f | .inr (e,_)=>sb r.1 e) then
    actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut r+
      ∑ q,actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut r q*frozenVec q
    else 0

local notation "A"=>actualOldNativeAllChannelSelectedAffineRows432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut sf sb frozenVec

theorem actualOldNativeAllChannelPhysicalDFIdentity432
    (f:RegisteredFace N.val)(c:Fin 3)(q:ActualOldDirectCol432 N):
    actualOldNativeAllChannelPhysicalDF432 (step:=step) V idH f c q=
      actualNativeCurvatureJet Ubar f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) q.1 q.2 c:=by
  unfold actualOldNativeAllChannelPhysicalDF432
  rw [actualOldNativeAffinePhysicalColumnIdentity432]
  simp only [actualOldNativeAffineSignedFieldIdentity432]

theorem actualOldNativeAllChannelPhysicalDQIdentity432
    (e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N):
    actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V idH e c q=
      actualOldDirectReferenceDQValue432 N Ubar (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH e) c q:=by
  unfold actualOldNativeAllChannelPhysicalDQ432
  rw [actualOldNativeAffinePhysicalColumnIdentity432]
  simp only [actualOldNativeAffineSignedFieldIdentity432]

theorem actualOldNativeAllChannelGatedFineIdentity432
    (f:RegisteredFace N.val)(c:Fin 3)(q:ActualOldDirectCol432 N):
    (A).L (idH,.inl (f,0,c)) q=if sf idH f then Real.sqrt (1/384:ℝ)*Real.sqrt row.cdfine*
      actualNativeCurvatureJet Ubar f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) q.1 q.2 c else 0:=by
  simp only [actualOldNativeAllChannelSelectedAffineRows432,actualOldNativeAllChannelRawL432,if_true,
    actualOldNativeAllChannelPhysicalDFIdentity432,mul_assoc]

theorem actualOldNativeAllChannelGatedNoiseIdentity432
    (e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N):
    (A).L (idH,.inr (e,c)) q=if sb idH e then (-Real.sqrt (1/384:ℝ)*Real.sqrt step.κ)*
      actualOldDirectReferenceDQValue432 N Ubar (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH e) c q else 0:=by
  simp only [actualOldNativeAllChannelSelectedAffineRows432,actualOldNativeAllChannelRawL432,
    actualOldNativeAllChannelPhysicalDQIdentity432,mul_assoc,mul_neg,neg_mul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelGatedFineIdentity432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelGatedNoiseIdentity432
