import XuGap.ActualCommonRNSpectralCompactCountable
import XuGap.ActualCommonRNSpectralCompactMember
import XuGap.ActualCommonRNPhysicalPrimitive
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
/-- A fixed countable seed list of true compact original momentum reads
can be appended to any original physical primitive roster. -/
def actualCompactSeedProfile : ℕ→ℕ→(C_c(FourMomentum,ℝ)):=
  Classical.choose actualCompactRealCountable
theorem actualCompactSeedProfile_dense (f:C_c(FourMomentum,ℝ)) (ε:ℝ) (hε:0<ε):
    ∃ n k,∀ p,‖f p-actualCompactSeedProfile n k p‖<ε:=
  Classical.choose_spec actualCompactRealCountable f ε hε

abbrev ActualCompactSeedIndex:=ℕ⊕(ℕ×ℕ)
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)

def actualCompactSeedEval :ActualCompactSeedIndex→H→L[ℂ]H
  | .inl n=>B n
  | .inr (n,k)=>S.read (actualCompactRealSymbol (actualCompactSeedProfile n k))

def actualCompactSeed (n:ℕ):H→L[ℂ]H:=
  actualCompactSeedEval S B ((Encodable.decode n).getD (.inl 0))

theorem actualCompactSeed_code (e:ActualCompactSeedIndex):
    actualCompactSeed S B (Encodable.encode e)=actualCompactSeedEval S B e:=by
  simp [actualCompactSeed,Encodable.encodek]

theorem actualCompactSeed_old (n:ℕ):
    actualCompactSeed S B (Encodable.encode (Sum.inl n:ActualCompactSeedIndex))=B n:=
  actualCompactSeed_code S B (.inl n)

theorem actualCompactSeed_mem (D:ℕ→H→L[ℂ]H)
    (hD:∀ n,∃ k,D k=actualCompactSeed S B n) (f:C_c(FourMomentum,ℝ)):
    S.read (actualCompactRealSymbol f)∈closure (range D):=by
  apply actualCompactRead_mem
  intro ε hε
  obtain ⟨n,k,h⟩:=actualCompactSeedProfile_dense f ε hε
  obtain ⟨j,hj⟩:=hD (Encodable.encode (Sum.inr (n,k):ActualCompactSeedIndex))
  refine ⟨j,actualCompactSeedProfile n k,?_,h⟩
  rw [hj,actualCompactSeed_code]
  rfl

theorem actualCompactSeed_center [CompleteSpace H] (P:H→L[ℂ]H)
    (hB:∀ n,Commute P (B n)) (hU:∀ x,Commute P (S.U x)) (n:ℕ):
    Commute P (actualCompactSeed S B n):=by
  unfold actualCompactSeed
  generalize ((Encodable.decode (α:=ActualCompactSeedIndex) n).getD (Sum.inl 0))=e
  rcases e with k|⟨k,l⟩
  · exact hB k
  · exact actualSectorsReadComm S P hU (actualCompactRealSymbol_bounded _)
#print axioms XuGap.actualCompactSeedProfile_dense
#print axioms XuGap.actualCompactSeed_mem
#print axioms XuGap.actualCompactSeed_center
end XuGap
