import ActualOldRegisteredMixedAbsoluteSums432
import ActualOldRegisteredWeightedEllAbs432

/-! The true actual original physical registered row/column
receipts as positive sums of actual Fourier coefficient
moments. No numerical row cap is supplied independently.
Complete doubled face index and 3-color roster exact.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val

def actualOldDoubledFaceEquiv432:HistTwo×Fin 2≃HistDoubledTwo where
  toFun a:=registeredDoubledFace a.1 a.2
  invFun a:=match a with | .inl I=>(I,0) | .inr I=>(I,1)
  left_inv:=by rintro ⟨I,j⟩;fin_cases j <;> simp [registeredDoubledFace]
  right_inv:=by intro a;cases a <;> simp [registeredDoubledFace]

theorem actualOldDoubledFaceColorSum432(f:HistDoubledTwo→Fin 3→ℝ):
    (∑I:HistTwo,∑j:Fin 2,∑c:Fin 3,f (registeredDoubledFace I j) c)=
       ∑a:HistDoubledTwo,∑c:Fin 3,f a c:=by
  rw [←Fintype.sum_prod_type]
  exact Fintype.sum_equiv actualOldDoubledFaceEquiv432 _ _ (fun _=>rfl)

variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Mn" => restrictActualRealMomentum (actualOrdinaryMn S step row)
local notation "Nsym" => restrictActualRealMomentum (actualOrdinaryN S step row)
local notation "Ell" => restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)
local notation "Ellc" => restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot)

def actualOldSameLevelFourierRowMoment432{A B:Type}[Fintype B](P:FlatSymbol A B)(R0:ℕ)(a:A):ℝ:=
  3*(∑u:Fin 4→Fin (2*R0+1),∑b:B,|actualPhysicalFourierCoefficient P (boundedLiftVector R0 u) a b|)
def actualOldSameLevelFourierColMoment432{A B:Type}[Fintype A](P:FlatSymbol A B)(R0:ℕ)(b:B):ℝ:=
  3*(∑u:Fin 4→Fin (2*R0+1),∑a:A,|actualPhysicalFourierCoefficient P (boundedLiftVector R0 u) a b|)

theorem actualOldPhysicalMfRowReceipt432(p:FC F):
    ∑q:CC C,|X.M (.inl p) q|≤
    3*(∑u:Fin 4→Fin (2*R+1),∑b:HistDoubledTwo,
      actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL p.1.1)
        (boundedLiftVector R u) (registeredDoubledFace p.1.2 p.2.1) b):=by
  have h:=actualOldMixedPhysicalRowAbs432 (N:=N)(M:=M) S step row Ubar R p.1.1
    (registeredDoubledFace p.1.2 p.2.1) p.2.2
  simp only [Fintype.sum_prod_type,registeredOrdinaryInput] 
  simpa only [actualOldDoubledFaceColorSum432] using h

theorem actualOldPhysicalMfColReceipt432(hNM:N.val=step.L*M.val)(q:CC C):
    ∑p:FC F,|X.M (.inl p) q|≤
    3*(∑u:Fin 4→Fin (2*R+1),∑a:HistDoubledTwo,∑r:MidResidue step.L,
      actualOldMixedCoeffWeight432 S step row r (boundedLiftVector R u) a
        (registeredDoubledFace q.1.2 q.2.1)):=by
  have h:=actualOldMixedPhysicalColumnAbs432 (N:=N)(M:=M) S step row hNM Ubar R q.1.1
    (registeredDoubledFace q.1.2 q.2.1) q.2.2
  simp only [Fintype.sum_prod_type,registeredOrdinaryInput]
  simpa only [actualOldDoubledFaceColorSum432] using h

theorem actualOldPhysicalMnRowReceipt432(p:BC B):
    ∑q:CC C,|X.M (.inr p) q|≤actualOldSameLevelFourierRowMoment432 Mn (R/step.L) p.1.2:=by
  have h:=actualOldSameLevelPhysicalRowAbs432 Mn W (R/step.L) p.1.1 p.1.2 p.2
  simp only [Fintype.sum_prod_type,registeredOrdinaryInput,registeredMn,actualOldSameLevelFourierRowMoment432]
  simpa only [actualOldDoubledFaceColorSum432] using h

theorem actualOldPhysicalMnColReceipt432(q:CC C):
    ∑p:BC B,|X.M (.inr p) q|≤
      actualOldSameLevelFourierColMoment432 Mn (R/step.L) (registeredDoubledFace q.1.2 q.2.1):=by
  simpa only [Fintype.sum_prod_type,registeredOrdinaryInput,registeredMn,actualOldSameLevelFourierColMoment432]
    using actualOldSameLevelPhysicalColumnAbs432 Mn W (R/step.L) q.1.1
      (registeredDoubledFace q.1.2 q.2.1) q.2.2

theorem actualOldPhysicalNRowReceipt432(p:K):
    ∑q:CC C,|X.N p q|≤actualOldSameLevelFourierRowMoment432 Nsym (R/step.L) p.2.1:=by
  have h:=actualOldSameLevelPhysicalRowAbs432 Nsym W (R/step.L) p.1 p.2.1 p.2.2
  simp only [Fintype.sum_prod_type,registeredOrdinaryInput,registeredN,actualOldSameLevelFourierRowMoment432]
  simpa only [actualOldDoubledFaceColorSum432] using h

theorem actualOldPhysicalNColReceipt432(q:CC C):
    ∑p:K,|X.N p q|≤
      actualOldSameLevelFourierColMoment432 Nsym (R/step.L) (registeredDoubledFace q.1.2 q.2.1):=by
  simpa only [Fintype.sum_prod_type,registeredOrdinaryInput,registeredN,actualOldSameLevelFourierColMoment432]
    using actualOldSameLevelPhysicalColumnAbs432 Nsym W (R/step.L) q.1.1
      (registeredDoubledFace q.1.2 q.2.1) q.2.2

theorem actualOldPhysicalEllRowReceipt432(p:F×Fin 3):
    ∑q:F×Fin 3,|X.ell p q|≤actualOldSameLevelFourierRowMoment432 Ell R p.1.2:=by
  simpa only [Fintype.sum_prod_type,registeredOrdinaryInput,actualOldSameLevelFourierRowMoment432]
    using actualOldSameLevelPhysicalRowAbs432 Ell U R p.1.1 p.1.2 p.2

theorem actualOldPhysicalEllColReceipt432(q:F×Fin 3):
    ∑p:F×Fin 3,|X.ell p q|≤actualOldSameLevelFourierColMoment432 Ell R q.1.2:=by
  simpa only [Fintype.sum_prod_type,registeredOrdinaryInput,actualOldSameLevelFourierColMoment432]
    using actualOldSameLevelPhysicalColumnAbs432 Ell U R q.1.1 q.1.2 q.2

theorem actualOldPhysicalCoarseEllRowReceipt432(p:C×Fin 3):
    ∑q:C×Fin 3,|X.ellc p q|≤actualOldSameLevelFourierRowMoment432 Ellc (R/step.L) p.1.2:=by
  simpa only [Fintype.sum_prod_type,registeredOrdinaryInput,registeredOutEll,actualOldSameLevelFourierRowMoment432]
    using actualOldSameLevelPhysicalRowAbs432 Ellc W (R/step.L) p.1.1 p.1.2 p.2

theorem actualOldPhysicalCoarseEllColReceipt432(q:C×Fin 3):
    ∑p:C×Fin 3,|X.ellc p q|≤actualOldSameLevelFourierColMoment432 Ellc (R/step.L) q.1.2:=by
  simpa only [Fintype.sum_prod_type,registeredOrdinaryInput,registeredOutEll,actualOldSameLevelFourierColMoment432]
    using actualOldSameLevelPhysicalColumnAbs432 Ellc W (R/step.L) q.1.1 q.1.2 q.2

theorem actualOldPhysicalCoarseEllWeightedReceipt432(cut:Paper.Lattice M)(p:C)(a:Fin 3)(hrsel:0<v.rsel):
    ∑q:C×Fin 3,|X.ellc (p,a) q|*Real.exp (X.dc p q.1/v.rsel)≤
      3*(∑u:Fin 4→Fin (2*(R/step.L)+1),∑I:HistTwo,
        |actualPhysicalFourierCoefficient Ellc (boundedLiftVector (R/step.L) u) p.2 I|*
          Real.exp (((canonicalRoute (boundedLiftVector (R/step.L) u)).length:ℝ)/v.rsel)):=by
  simpa only [Fintype.sum_prod_type,registeredOrdinaryInput,registeredOutEll]
    using actualOldWeightedEllRowAbs432 Ellc W cut (R/step.L) v.rsel hrsel p a
end
end Step17Source.Occupied.Marked
