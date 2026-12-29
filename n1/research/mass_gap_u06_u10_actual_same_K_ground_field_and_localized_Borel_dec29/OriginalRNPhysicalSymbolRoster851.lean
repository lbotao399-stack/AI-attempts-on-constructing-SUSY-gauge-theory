import XuGap.OriginalRNLorentzSeed851
import XuGap.ActualCommonRNSpectralPrimaryPhysicalApprox
namespace XuGap.NativeSchwartz
noncomputable section
open Set
abbrev OriginalRNPhysicalSymbolIndex851 (I:Type) :=
  ℚ⊕(ℕ⊕((ℕ×OriginalU06RationalMomentum851)⊕(ℕ⊕(OriginalU06RationalMomentum851⊕(I×OriginalU06RationalMomentum851)))))

variable {I:Type} [Encodable I] (P:I→Momentum→Momentum)

def originalRNPhysicalSymbol851:OriginalRNPhysicalSymbolIndex851 I→FourMomentum→ℂ
  | .inl r=>originalWordHeatSymbol851 (max (r:ℝ) 0)
  | .inr (.inl n)=>originalU06InverseSymbol851 (originalU06Height851 n) (1+(n:ℝ))
  | .inr (.inr (.inl (j,x)))=>fun p=>translationWave (splitPosition ((1:ℝ)⁻¹•originalU06RationalMomentum851 x)) p*actualEnergyWindowSymbol 1 j p
  | .inr (.inr (.inr (.inl j)))=>sliceSymbol j
  | .inr (.inr (.inr (.inr (.inl x))))=>translationWave (splitPosition (originalU06RationalMomentum851 x))
  | .inr (.inr (.inr (.inr (.inr (i,x)))))=>translationWave (splitPosition (P i (originalU06RationalMomentum851 x)))

omit [Encodable I] in
theorem originalRNPhysicalSymbolBounded851 (e:OriginalRNPhysicalSymbolIndex851 I):
    BoundedSymbol (originalRNPhysicalSymbol851 P e):=by
  rcases e with r | (n | (⟨j,x⟩ | (j | (x | ⟨i,x⟩))))
  · exact originalWordHeatBounded851 (le_max_right _ _)
  · exact originalU06InverseBounded851 (originalU06Height_positive851 n).le (by positivity)
  · exact (translationWave_bounded _).product (actualEnergyWindowSymbol_bounded _ _)
  · exact slice_bounded _
  · exact translationWave_bounded _
  · exact translationWave_bounded _

omit [Encodable I] in
theorem originalRNPhysicalSymbolApprox851 (e:OriginalRNPhysicalSymbolIndex851 I):
    ActualCompactApprox (originalRNPhysicalSymbol851 P e):=by
  rcases e with r | (n | (⟨j,x⟩ | (j | (x | ⟨i,x⟩))))
  · exact originalHeatCompactApprox851 (le_max_right _ _)
  · exact originalInverseCompactApprox851 (originalU06Height_positive851 n).le (by positivity)
  · exact actualWindowWaveCompactApprox851 1 zero_le_one j _
  · exact actualCompactApprox_slice _
  · exact actualCompactApprox_wave _
  · exact actualCompactApprox_wave _

def originalRNPhysicalSymbolCode851 (n:ℕ):OriginalRNPhysicalSymbolIndex851 I:=
  (Encodable.decode n).getD (.inl 0)

def originalRNPhysicalSymbolFamily851 (n:ℕ):FourMomentum→ℂ:=
  originalRNPhysicalSymbol851 P (originalRNPhysicalSymbolCode851 n)

theorem originalRNPhysicalSymbolFamilyBounded851 (n:ℕ):BoundedSymbol (originalRNPhysicalSymbolFamily851 P n):=
  originalRNPhysicalSymbolBounded851 P _

theorem originalRNPhysicalSymbolFamilyApprox851 (n:ℕ):ActualCompactApprox (originalRNPhysicalSymbolFamily851 P n):=
  originalRNPhysicalSymbolApprox851 P _

variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)
def originalRNPhysicalSeedEval851 : ℕ⊕OriginalRNPhysicalSymbolIndex851 I→H→L[ℂ]H
  | .inl n=>B n
  | .inr e=>S.read (originalRNPhysicalSymbol851 P e)
def originalRNPhysicalSeed851 (n:ℕ):H→L[ℂ]H:=
  originalRNPhysicalSeedEval851 P S B ((Encodable.decode n).getD (.inl 0))
def originalRNPhysicalSeedCode851 (e:OriginalRNPhysicalSymbolIndex851 I):ℕ:=
  Encodable.encode (.inr e:ℕ⊕OriginalRNPhysicalSymbolIndex851 I)
def originalRNPhysicalSeedFamilyIdx851 (n:ℕ):ℕ:=
  originalRNPhysicalSeedCode851 (originalRNPhysicalSymbolCode851 (I:=I) n)

theorem originalRNPhysicalSeedFamilyRead851 (n:ℕ):
    originalRNPhysicalSeed851 P S B (originalRNPhysicalSeedFamilyIdx851 (I:=I) n)=S.read (originalRNPhysicalSymbolFamily851 P n):=by
  unfold originalRNPhysicalSeed851 originalRNPhysicalSeedFamilyIdx851 originalRNPhysicalSeedCode851
  rw [Encodable.encodek]
  rfl

theorem originalRNPhysicalSeedOld851 (n:ℕ):
    originalRNPhysicalSeed851 P S B (Encodable.encode (.inl n:ℕ⊕OriginalRNPhysicalSymbolIndex851 I))=B n:=by
  unfold originalRNPhysicalSeed851
  rw [Encodable.encodek]
  rfl

theorem originalRNPhysicalSeed_center851 [CompleteSpace H] (Z:H→L[ℂ]H)
    (hB:∀ n,Commute Z (B n)) (hU:∀ x,Commute Z (S.U x)) (n:ℕ):
    Commute Z (originalRNPhysicalSeed851 P S B n):=by
  unfold originalRNPhysicalSeed851
  generalize ((Encodable.decode (α:=ℕ⊕OriginalRNPhysicalSymbolIndex851 I) n).getD (.inl 0))=e
  rcases e with k|k
  · exact hB k
  · exact actualSectorsReadComm S Z hU (originalRNPhysicalSymbolBounded851 P k)

#print axioms originalRNPhysicalSymbolFamilyBounded851
#print axioms originalRNPhysicalSymbolFamilyApprox851
#print axioms originalRNPhysicalSeedFamilyRead851
#print axioms originalRNPhysicalSeedOld851
#print axioms originalRNPhysicalSeed_center851
end
end XuGap.NativeSchwartz
