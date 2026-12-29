import XuGap.ActualCommonRNSpectralCompactSeed
import XuGap.OriginalRNStarOperatorRoster851
import XuGap.ActualCommonRNSpectralCompactUnitOriginal
import XuGap.ActualCommonRNSpectralCompactComplexSymbol
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)
/-- Append literal compact approximate-unit reads, then the true
countable dense compact spectral seed, then close under exact star algebra.
All original B0 primitive entries remain present. -/
def actualUnitSeedEval : ℕ⊕ℕ→H→L[ℂ]H
  | .inl n=>B n
  | .inr n=>S.read (actualCompactRealSymbol (actualCompactUnit n))
def actualUnitSeed (n:ℕ):H→L[ℂ]H:=actualUnitSeedEval S B ((Encodable.decode n).getD (.inl 0))
omit [CompleteSpace H] in
theorem actualUnitSeed_code(e:ℕ⊕ℕ):actualUnitSeed S B (Encodable.encode e)=actualUnitSeedEval S B e:=by
  simp [actualUnitSeed,Encodable.encodek]

def actualCompleteSpectralSeed:=originalRNStarOpRoster851 (actualCompactSeed S (actualUnitSeed S B))
def actualCompleteSpectralOldCode (n:ℕ):ℕ:=
  Encodable.encode (OriginalRNStarOpExpr851.seed (Encodable.encode (Sum.inl (Encodable.encode (Sum.inl n:ℕ⊕ℕ)):ActualCompactSeedIndex)))
def actualCompleteSpectralUnitCode (n:ℕ):ℕ:=
  Encodable.encode (OriginalRNStarOpExpr851.seed (Encodable.encode (Sum.inl (Encodable.encode (Sum.inr n:ℕ⊕ℕ)):ActualCompactSeedIndex)))
theorem actualCompleteSpectralOld_read (n:ℕ):actualCompleteSpectralSeed S B (actualCompleteSpectralOldCode n)=B n:=by
  unfold actualCompleteSpectralSeed actualCompleteSpectralOldCode
  rw [originalRNStarOpRoster_seed851,actualCompactSeed_old,actualUnitSeed_code]
  rfl
theorem actualCompleteSpectralUnit_read (n:ℕ):actualCompleteSpectralSeed S B (actualCompleteSpectralUnitCode n)=S.read (actualCompactRealSymbol (actualCompactUnit n)):=by
  unfold actualCompleteSpectralSeed actualCompleteSpectralUnitCode
  rw [originalRNStarOpRoster_seed851,actualCompactSeed_old,actualUnitSeed_code]
  rfl

theorem actualCompleteSpectralReal_mem (f:C_c(FourMomentum,ℝ)):
    S.read (actualCompactRealSymbol f)∈closure (range (actualCompleteSpectralSeed S B)):=by
  apply actualCompactSeed_mem S (actualUnitSeed S B)
  intro n
  exact ⟨Encodable.encode (OriginalRNStarOpExpr851.seed n),originalRNStarOpRoster_seed851 _ _⟩

theorem actualCompleteSpectralSeed_center (P:H→L[ℂ]H) (hP:star P=P)
    (hB:∀ n,Commute P (B n)) (hU:∀ x,Commute P (S.U x)) (n:ℕ):
    Commute P (actualCompleteSpectralSeed S B n):=by
  unfold actualCompleteSpectralSeed
  apply originalRNStarOpRoster_center851 _ P hP _ n
  apply actualCompactSeed_center _ _ P _ hU
  intro n
  unfold actualUnitSeed
  generalize ((Encodable.decode (α:=ℕ⊕ℕ) n).getD (Sum.inl 0))=e
  rcases e with n|n
  · exact hB n
  · exact actualSectorsReadComm S P hU (actualCompactRealSymbol_bounded _)

theorem actualCompleteSpectralComplex_mem (f:C_c(FourMomentum,ℂ)):
    S.read (⇑f)∈closure (range (actualCompleteSpectralSeed S B)):=by
  let D:=actualCompleteSpectralSeed S B
  let seed:=actualCompactSeed S (actualUnitSeed S B)
  have hAdd:∀ n m,∃ k,D k=D n+D m:=fun n m=>(originalRNStarOpRoster_closed851 seed n m 0).2.1
  have hSmul:∀ (a:ℚ×ℚ) n,∃ k,D k=actualRatComplex a•D n:=
    fun a n=>(originalRNStarOpRoster_closed851 seed n n a).2.2.2.2.1
  obtain ⟨hA,_⟩:=actualPrimitiveClosureAdd D hAdd (fun _=> (0:ℂ)) continuous_const (by simp)
  obtain ⟨hC,_⟩:=actualPrimitiveClosureComplex D hSmul (fun _=> (0:ℂ)) continuous_const (by simp)
  exact actualCompactComplex_mem S D (actualCompleteSpectralReal_mem S B) hA hC f
#print axioms actualCompleteSpectralComplex_mem
#print axioms actualCompleteSpectralOld_read
#print axioms actualCompleteSpectralUnit_read
#print axioms actualCompleteSpectralReal_mem
#print axioms actualCompleteSpectralSeed_center
end XuGap.NativeSchwartz
