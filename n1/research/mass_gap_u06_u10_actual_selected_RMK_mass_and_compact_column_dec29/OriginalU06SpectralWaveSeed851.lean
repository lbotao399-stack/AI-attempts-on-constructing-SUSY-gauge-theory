import XuGap.OriginalRNClosureDenseIntegral851
import XuGap.OriginalU06ActualHeatSeedRoster851
namespace XuGap.NativeSchwartz
noncomputable section
open Set Topology
abbrev OriginalU06RationalMomentum851:=Fin 4→ℚ
def originalU06RationalMomentum851 (x:OriginalU06RationalMomentum851):Momentum:=fun i=>x i

theorem originalU06RationalMomentum_dense851:DenseRange originalU06RationalMomentum851:=by
  exact DenseRange.piMap (fun _ :Fin 4=>Rat.denseRange_cast)

theorem originalU06RationalMomentum_countable851: (Set.range originalU06RationalMomentum851).Countable:=
  Set.countable_range _

abbrev OriginalU06SpectralIndex851 := ℕ ⊕ ((ℕ×OriginalU06RationalMomentum851) ⊕ (ℕ⊕ℕ))
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)

def originalU06SpectralSeedEval851 : OriginalU06SpectralIndex851→H→L[ℂ]H
 | .inl n=>B n
 | .inr (.inl (j,x))=>actualWindowWave S 1 j (originalU06RationalMomentum851 x)
 | .inr (.inr (.inl n))=>originalU06Inverse851 S (originalU06Height851 n) (1+(n:ℝ))
 | .inr (.inr (.inr n))=>S.resolution.band n

def originalU06SpectralSeed851 (n:ℕ):H→L[ℂ]H:=
  originalU06SpectralSeedEval851 S B ((Encodable.decode n).getD (.inl 0))

def originalU06SpectralRoster851:ℕ→H→L[ℂ]H:=
  originalRNOpRoster851 (originalU06SpectralSeed851 S B)

def originalU06SpectralCode851 (e:OriginalU06SpectralIndex851):ℕ:=
  Encodable.encode (OriginalRNOpExpr851.seed (Encodable.encode e))

theorem originalU06SpectralCode_read851 (e:OriginalU06SpectralIndex851):
    originalU06SpectralRoster851 S B (originalU06SpectralCode851 e)=originalU06SpectralSeedEval851 S B e:=by
  unfold originalU06SpectralRoster851 originalU06SpectralCode851
  rw [originalRNOpRoster_seed851]
  simp [originalU06SpectralSeed851,Encodable.encodek]

theorem originalU06SpectralSeed_center851 [CompleteSpace H] (P:H→L[ℂ]H)
    (hB:∀ n,Commute P (B n))
    (hU:∀ x,Commute P (S.U x)) (n:ℕ):
    Commute P (originalU06SpectralRoster851 S B n):=by
  apply originalRNOpRoster_center851
  intro j
  unfold originalU06SpectralSeed851
  generalize ((Encodable.decode (α:=OriginalU06SpectralIndex851) j).getD (Sum.inl 0))=e
  rcases e with k|(⟨k,x⟩|(k|k))
  · exact hB k
  · exact (hU (splitPosition (1⁻¹ •originalU06RationalMomentum851 x))).mul_right (actualSectorsReadComm S P hU (actualEnergyWindowSymbol_bounded 1 k))
  · exact actualSectorsReadComm S P hU (originalU06InverseBounded851
      (originalU06Height_positive851 k).le (by positivity))
  · exact actualSectorsReadComm S P hU (slice_bounded k)

#print axioms originalU06RationalMomentum_dense851
#print axioms originalU06RationalMomentum_countable851
#print axioms originalU06SpectralCode_read851
#print axioms originalU06SpectralSeed_center851
end
end XuGap.NativeSchwartz
