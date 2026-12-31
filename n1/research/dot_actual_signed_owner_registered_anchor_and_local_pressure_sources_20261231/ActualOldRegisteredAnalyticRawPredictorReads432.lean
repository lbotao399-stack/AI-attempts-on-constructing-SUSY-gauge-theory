import ActualOldRegisteredAnalyticSixRowsMeasurable432
import ActualOldReverseOptionalAnalyticExtensionMeasurable432

/-! Actual analytic short row equality with its measurable
Q extension: only the true noise link of noise row or the
complete original possible M_n inputs of a mismatch row
need analytic minimizing-Q reads. Fine/coarse/complement/
defect do NOT query Q in these formulas.
Use declared structural potential BEFORE numerical labels,
not a mask derived from numerical zero. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap ActualFiniteSU2OverlapU01 ActualPhysicalRowPriceBinding851
  ActualSixPhysicalRows851 ActualEnergyOccurrence851
open scoped BigOperators Matrix
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "F"=>RegisteredFace n
local notation "B"=>RegisteredBond m
local notation "C"=>RegisteredFace m
local notation "K"=>RegisteredComplement m
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
variable (c:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (U Ubar:Config n)(V Q Q':Config m)(R:ℕ)
local notation "D" => (registeredOrdinaryInput S step c v U Ubar V Q R).eval
local notation "E" => (registeredOrdinaryInput S step c v U Ubar V Q' R).eval
variable (pot:C→Finset B)

/-- Complete registered canonical actual possible M_n support
of each mismatch output; include all physical color rows.
Other raw Q paths occur only in literal noise bond chord. -/
def actualOldAnalyticRawPredictorReads432:RawRow F B C K→Finset B
  | .inl _=>∅
  | .inr (.inl b)=>{b}
  | .inr (.inr (.inl _))=>∅
  | .inr (.inr (.inr (.inl q)))=>pot q
  | .inr (.inr (.inr (.inr _)))=>∅

theorem actualOldRegisteredAnalyticNoiseReadEq432(b:B)(h:Q b=Q' b):
    D.n b=E.n b ∧ ∀a:Fin 3,D.noise (b,a)=E.noise (b,a):=by
  constructor
  · simp [Input.eval,physicalRows,registeredOrdinaryInput,Input.noiseGroup,h]
  · intro a
    simp [Input.eval,physicalRows,registeredOrdinaryInput,Input.noiseGroup,h]

/-- Same U, Ubar and V; changing only Q leaves all other
actual row coordinates and transport matrices literally
unchanged. On a mismatch row use the registered potential
of M_n and drop zero terms outside that potential only. -/
theorem actualOldRegisteredAnalyticRawPredictorReadEq432
    (p:RawRow F B C K)
    (hpot:∀q b a i d,b∉pot q→D.M (.inr (b,a)) (q,i,d)=0)
    (hQ:∀b∈actualOldAnalyticRawPredictorReads432 pot p,Q b=Q' b):
    actualOldAnalyticRawValue432 D p=actualOldAnalyticRawValue432 E p:=by
  have hM:D.M=E.M:=rfl
  have hN:D.N=E.N:=rfl
  have hf:D.fine=E.fine:=rfl
  have hc:D.coarse=E.coarse:=rfl
  have hr:D.r=E.r:=rfl
  have hrc:D.rc=E.rc:=rfl
  rcases p with p|b|q|q|k|q
  · simp [actualOldAnalyticRawValue432,actualOldAnalyticFineBase432,actualOldAnalyticPull432,
      hf,hM,hc,hr]
  · have hn:=actualOldRegisteredAnalyticNoiseReadEq432 S step c v U Ubar V Q Q' R b
      (hQ b (by simp [actualOldAnalyticRawPredictorReads432]))
    simp [actualOldAnalyticRawValue432,noiseBase,actualOldAnalyticPull432,hM,hc,hn.1,hn.2]
  · simp [actualOldAnalyticRawValue432,actualOldAnalyticCoarseBase432,hc,hrc]
  · unfold actualOldAnalyticRawValue432
    simp only [hM,hc]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro d _
    congr 2
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro p _
    rcases p with p|p
    · simp [eAll,hf]
    · by_cases hp:p.1∈pot q
      · have hn:=actualOldRegisteredAnalyticNoiseReadEq432 S step c v U Ubar V Q Q' R p.1
          (hQ _ (by simpa [actualOldAnalyticRawPredictorReads432] using hp))
        simp [eAll,hn.2]
      · have hz:=hpot q p.1 p.2 i d hp
        simp [Matrix.transpose_apply,←hM,hz]
  · simp [actualOldAnalyticRawValue432,actualOldAnalyticCompl432,hc,hN]
  · simp [actualOldAnalyticRawValue432,defectMatrix,hc,hM,hN]

end
end Step17Source.Occupied.HardTwo
