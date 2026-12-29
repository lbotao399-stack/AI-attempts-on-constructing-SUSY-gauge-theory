import XuGap.OriginalRNStarOperatorRoster851
import XuGap.OriginalU06SpectralWaveSeed851
import XuGap.OriginalRNLorentzFiniteProduct851
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology
abbrev OriginalRNLorentzSeedIndex851 (I:Type):=ℕ⊕(I⊕((I×OriginalU06RationalMomentum851)⊕OriginalU06RationalMomentum851))
variable {H L I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] [Encodable I] {S:JointSpectrum H} (A:LorentzAction S L)
  (g:I→L) (B:ℕ→H→L[ℂ]H)

def originalRNLorentzSeedEval851:OriginalRNLorentzSeedIndex851 I→H→L[ℂ]H
  | .inl n=>B n
  | .inr (.inl i)=>originalRNLorentzBounded851 A (g i)
  | .inr (.inr (.inl (i,x)))=>S.move (A.position (g i) (originalU06RationalMomentum851 x))
  | .inr (.inr (.inr x))=>S.move (originalU06RationalMomentum851 x)

def originalRNLorentzSeed851 (n:ℕ):H→L[ℂ]H:=
  originalRNLorentzSeedEval851 A g B ((Encodable.decode n).getD (.inl 0))

def originalRNLorentzStarRoster851:ℕ→H→L[ℂ]H:=
  originalRNStarOpRoster851 (originalRNLorentzSeed851 A g B)

def originalRNLorentzSeedCode851 (e:OriginalRNLorentzSeedIndex851 I):ℕ:=
  Encodable.encode (OriginalRNStarOpExpr851.seed (Encodable.encode e))

theorem originalRNLorentzSeed_read851 (e:OriginalRNLorentzSeedIndex851 I):
    originalRNLorentzStarRoster851 A g B (originalRNLorentzSeedCode851 e)=originalRNLorentzSeedEval851 A g B e:=by
  unfold originalRNLorentzStarRoster851 originalRNLorentzSeedCode851
  rw [originalRNStarOpRoster_seed851]
  simp [originalRNLorentzSeed851,Encodable.encodek]

theorem originalRNLorentzSeed_center851 (P:H→L[ℂ]H) (hP:star P=P)
    (hB:∀ n,Commute P (B n))
    (hW:∀ a,Commute P (originalRNLorentzBounded851 A a))
    (hU:∀ x,Commute P (S.move x)) (n:ℕ):
    Commute P (originalRNLorentzStarRoster851 A g B n):=by
  apply originalRNStarOpRoster_center851 _ P hP
  intro j
  unfold originalRNLorentzSeed851
  generalize ((Encodable.decode (α:=OriginalRNLorentzSeedIndex851 I) j).getD (Sum.inl 0))=x
  rcases x with k|(i|(⟨i,x⟩|x))
  · exact hB k
  · exact hW (g i)
  · exact hU _
  · exact hU _

#print axioms originalRNLorentzSeed_read851
#print axioms originalRNLorentzSeed_center851
end
end XuGap.NativeSchwartz
