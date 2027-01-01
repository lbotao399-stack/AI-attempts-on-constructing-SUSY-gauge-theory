import ActualOldWeakCutContourReceipts432

/-! The true registered ordinary X (raw U ell, copied Ubar M_f,
held W M_n/N/ellc), exact uncut physical M0/N0/ell0/ellc0.
All numerical weak row/column differences follow from their
actual before-L contour coefficients and genuine local short
stored-link reads. No independently supplied matrix row norm. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairPathCompatibility851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
local notation "K" => RegisteredComplement M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R Rf Rc:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "M0" => actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
local notation "N0" => actualOldUncutFlatN432 (M:=M) steps step row
local notation "Ell0" => actualOldUncutFlatFineEll432 (N:=N) steps row
local notation "EllC0" => actualOldUncutFlatCoarseEll432 (M:=M) steps step row
local notation "Mn" => restrictActualRealMomentum (actualOrdinaryMn S step row)
local notation "Nsym" => restrictActualRealMomentum (actualOrdinaryN S step row)
local notation "Ell" => restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)
local notation "Ellc" => restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step)
  row.σout row.cdout row.outRoot)
variable (η Kf Kn Kcomp Kfine Kcoarse δ:ℝ)(hδ:0≤δ)
variable (A:ActualOldFourierContourRateReceipts432 S step row η Kf Kn Kcomp Kfine Kcoarse)
local notation "G" => actualOldGeometricRootCap432 (η/2)
def actualOldWeakSameCap432(η K δ:ℝ)(r:ℕ):ℝ:=
  2*K*(δ*(2/η)+Real.exp (-(η/2)*(r:ℝ)))*actualOldGeometricRootCap432 (η/2)
def actualOldWeakMixedCap432(η K δ:ℝ)(L r:ℕ):ℝ:=
  2*(K/(L:ℝ)^2)*(δ*(2*(L:ℝ)/η+2*L)+Real.exp (-(η/2)*((r:ℝ)-2*L)/L))*
    actualOldGeometricRootCap432 (η/2)

local notation "Df" => actualOldWeakMixedCap432 η Kf δ step.L Rf
local notation "Dn" => actualOldWeakSameCap432 η Kn δ Rc
local notation "Dk" => actualOldWeakSameCap432 η Kcomp δ Rc
local notation "De" => actualOldWeakSameCap432 η Kfine δ Rf
local notation "Dec" => actualOldWeakSameCap432 η Kcoarse δ Rc
local notation "r" x=>registeredResidue step.L step.hL x
local notation "mPath" x z=>canonicalRoute (registeredMixedDisplacement step.L
  (actualCenteredMidResidue step.L (r x)) z)

def actualOldPhysicalSameRowWeak432{n:ℕ}[NeZero n](U:Config n)(r:ℕ)(δ:ℝ)(x:Site n):Prop:=
  ∀z:LiftVector,(canonicalRoute z).length≤r→
    ∀e∈actualRouteReads x (canonicalRoute z),chord (U e)≤δ

def actualOldPhysicalSameColWeak432{n:ℕ}[NeZero n](U:Config n)(r:ℕ)(δ:ℝ)(y:Site n):Prop:=
  ∀x:Site n,∀z:LiftVector,(canonicalRoute z).length≤r→endSigned x (canonicalRoute z)=y→
    ∀e∈actualRouteReads x (canonicalRoute z),chord (U e)≤δ

def actualOldPhysicalMixedRowWeak432(x:Site N.val):Prop:=
  ∀z:LiftVector,(mPath x z).length≤Rf→
    ∀e∈actualRouteReads x (mPath x z),chord (Ubar e)≤δ

def actualOldPhysicalMixedColWeak432(y:Site M.val):Prop:=
  ∀x:Site N.val,∀z:LiftVector,registeredCellHit (nativeCenteredParent step.L x) z y→
    (mPath x z).length≤Rf→∀e∈actualRouteReads x (mPath x z),chord (Ubar e)≤δ

theorem actualOldWeakPhysicalMfRow432(hRf:Rf≤R)(p:FC F)
    (hWeak:actualOldPhysicalMixedRowWeak432 step Ubar Rf δ p.1.1):
    ∑q:CC C,|X.M (.inl p) q-M0 (.inl p) q|≤3*(Fintype.card HistDoubledTwo:ℝ)*Df:=by
  have hAbs:∀r:MidResidue step.L,∀a b,Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient
    (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))) z a b|):=
    fun r=>actualOldContourAbsoluteSummable432 _ η (Kf/(step.L:ℝ)^2) A.ηpos
      (by positivity) (A.mf r)
  have hW:=actualOldMixedContourWeakReceipt432 S step row η Kf A.ηpos A.fineNonneg A.mf Rf δ hδ
  have h:=actualOldMixedWeakCutRow432 S step row Ubar R Rf hRf δ hδ hAbs
    (fun r a b=>(hW r a b).1) p.1.1 (registeredDoubledFace p.1.2 p.2.1) p.2.2 hWeak
  simp only [Fintype.sum_prod_type,registeredOrdinaryInput,actualOldUncutFlatM432]
  rw [actualOldDoubledFaceColorSum432]
  exact h.trans (by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _≤∑b:HistDoubledTwo,Df:=Finset.sum_le_sum (fun b _=>(hW _ _ b).2)
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc])

theorem actualOldWeakPhysicalMfCol432(hNM:N.val=step.L*M.val)(hRf:Rf≤R)(q:CC C)
    (hWeak:actualOldPhysicalMixedColWeak432 step Ubar Rf δ q.1.1):
    ∑p:FC F,|X.M (.inl p) q-M0 (.inl p) q|≤
      3*(Fintype.card HistDoubledTwo:ℝ)*(step.L:ℝ)^4*Df:=by
  have hAbs:∀r:MidResidue step.L,∀a b,Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient
    (restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))) z a b|):=
    fun r=>actualOldContourAbsoluteSummable432 _ η (Kf/(step.L:ℝ)^2) A.ηpos
      (by positivity) (A.mf r)
  have hW:=actualOldMixedContourWeakReceipt432 S step row η Kf A.ηpos A.fineNonneg A.mf Rf δ hδ
  have h:=actualOldMixedWeakCutCol432 S step row Ubar R Rf hRf δ hδ hAbs
    (fun r a b=>(hW r a b).1) hNM q.1.1 (registeredDoubledFace q.1.2 q.2.1) q.2.2 hWeak
  simp only [Fintype.sum_prod_type,registeredOrdinaryInput,actualOldUncutFlatM432]
  rw [actualOldDoubledFaceColorSum432]
  exact h.trans (by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _≤∑a:HistDoubledTwo,∑r:MidResidue step.L,Df:=
        Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun r _=>(hW r a _).2))
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,MidResidue,Fintype.card_pi,mul_assoc])

theorem actualOldWeakPhysicalMnRow432(hRc:Rc≤R/step.L)(p:BC B)
    (hWeak:actualOldPhysicalSameRowWeak432 W Rc δ p.1.1):
    ∑q:CC C,|X.M (.inr p) q-M0 (.inr p) q|≤3*(Fintype.card HistDoubledTwo:ℝ)*Dn:=by
  have hAbs:=actualOldContourAbsoluteSummable432 Mn η Kn A.ηpos A.noiseNonneg A.mn
  have hW:=actualOldSameLevelContourWeakReceipt432 Mn η Kn A.ηpos A.noiseNonneg A.mn Rc δ hδ
  have h:=actualOldSameLevelWeakCutRow432 Mn W (R/step.L) Rc hRc δ hδ hAbs
    (fun a b=>(hW a b).1) p.1.1 p.1.2 p.2 hWeak
  simp only [Fintype.sum_prod_type,registeredOrdinaryInput,registeredMn,actualOldUncutFlatM432]
  rw [actualOldDoubledFaceColorSum432]
  exact h.trans (by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _≤∑b:HistDoubledTwo,Dn:=Finset.sum_le_sum (fun b _=>(hW p.1.2 b).2)
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc])

theorem actualOldWeakPhysicalMnCol432(hRc:Rc≤R/step.L)(q:CC C)
    (hWeak:actualOldPhysicalSameColWeak432 W Rc δ q.1.1):
    ∑p:BC B,|X.M (.inr p) q-M0 (.inr p) q|≤3*4*Dn:=by
  have hAbs:=actualOldContourAbsoluteSummable432 Mn η Kn A.ηpos A.noiseNonneg A.mn
  have hW:=actualOldSameLevelContourWeakReceipt432 Mn η Kn A.ηpos A.noiseNonneg A.mn Rc δ hδ
  have h:=actualOldSameLevelWeakCutCol432 Mn W (R/step.L) Rc hRc δ hδ hAbs
    (fun a b=>(hW a b).1) q.1.1 (registeredDoubledFace q.1.2 q.2.1) q.2.2 hWeak
  simp only [Fintype.sum_prod_type,registeredOrdinaryInput,registeredMn,actualOldUncutFlatM432]
  exact h.trans (by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _≤∑a:Fin 4,Dn:=Finset.sum_le_sum (fun a _=>(hW a _).2)
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc])

theorem actualOldWeakPhysicalNRow432(hRc:Rc≤R/step.L)(p:K)
    (hWeak:actualOldPhysicalSameRowWeak432 W Rc δ p.1):
    ∑q:CC C,|X.N p q-N0 p q|≤3*(Fintype.card HistDoubledTwo:ℝ)*Dk:=by
  have hAbs:=actualOldContourAbsoluteSummable432 Nsym η Kcomp A.ηpos A.compNonneg A.comp
  have hW:=actualOldSameLevelContourWeakReceipt432 Nsym η Kcomp A.ηpos A.compNonneg A.comp Rc δ hδ
  have h:=actualOldSameLevelWeakCutRow432 Nsym W (R/step.L) Rc hRc δ hδ hAbs
    (fun a b=>(hW a b).1) p.1 p.2.1 p.2.2 hWeak
  simp only [Fintype.sum_prod_type,registeredOrdinaryInput,registeredN,actualOldUncutFlatN432]
  rw [actualOldDoubledFaceColorSum432]
  exact h.trans (by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _≤∑b:HistDoubledTwo,Dk:=Finset.sum_le_sum (fun b _=>(hW p.2.1 b).2)
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc])

theorem actualOldWeakPhysicalNCol432(hRc:Rc≤R/step.L)(q:CC C)
    (hWeak:actualOldPhysicalSameColWeak432 W Rc δ q.1.1):
    ∑p:K,|X.N p q-N0 p q|≤3*(Fintype.card HistComplement:ℝ)*Dk:=by
  have hAbs:=actualOldContourAbsoluteSummable432 Nsym η Kcomp A.ηpos A.compNonneg A.comp
  have hW:=actualOldSameLevelContourWeakReceipt432 Nsym η Kcomp A.ηpos A.compNonneg A.comp Rc δ hδ
  have h:=actualOldSameLevelWeakCutCol432 Nsym W (R/step.L) Rc hRc δ hδ hAbs
    (fun a b=>(hW a b).1) q.1.1 (registeredDoubledFace q.1.2 q.2.1) q.2.2 hWeak
  simp only [Fintype.sum_prod_type,registeredOrdinaryInput,registeredN,actualOldUncutFlatN432]
  exact h.trans (by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _≤∑a:HistComplement,Dk:=Finset.sum_le_sum (fun a _=>(hW a _).2)
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc])

end
end Step17Source.Occupied.Marked
