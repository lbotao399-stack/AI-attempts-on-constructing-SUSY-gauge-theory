import XuGap.OriginalRNOperatorAlgebraRoster851
import XuGap.OriginalU06ActualPVMHeat851
import XuGap.OriginalU06RationalHeatFamily851
namespace XuGap.NativeSchwartz
noncomputable section
abbrev OriginalU06HeatSeedIndex851 (ι:Type) := ℕ ⊕ ((ι×ℚ) ⊕ ℚ)
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Encodable ι]
 {S:JointSpectrum H} (B:ℕ→H→L[ℂ]H) (M:ι→OriginalU06HeatFamily851 S)
def originalU06HeatSeedEval851 : OriginalU06HeatSeedIndex851 ι→H→L[ℂ]H
  | .inl n=>B n
  | .inr (.inl (i,r))=>if 0<r then (M i).matrix r else 0
  | .inr (.inr r)=>if 0≤r then originalU06HeatOp851 S r else 0

def originalU06HeatSeed851 (n:ℕ):H→L[ℂ]H:=
  originalU06HeatSeedEval851 B M ((Encodable.decode n).getD (.inl 0))

def originalU06AlgebraSeed851 : ℕ→H→L[ℂ]H :=
  originalRNOpRoster851 (originalU06HeatSeed851 B M)

def originalU06SeedCode851 (e:OriginalU06HeatSeedIndex851 ι):ℕ:=
  Encodable.encode (OriginalRNOpExpr851.seed (Encodable.encode e))

theorem originalU06SeedCode_read851 (e:OriginalU06HeatSeedIndex851 ι):
    originalU06AlgebraSeed851 B M (originalU06SeedCode851 e)=originalU06HeatSeedEval851 B M e := by
  unfold originalU06AlgebraSeed851 originalU06SeedCode851
  rw [originalRNOpRoster_seed851]
  simp [originalU06HeatSeed851,Encodable.encodek]

theorem originalU06Seed_old851 (n:ℕ):
    originalU06AlgebraSeed851 B M (originalU06SeedCode851 (.inl n:OriginalU06HeatSeedIndex851 ι))=B n:=
  originalU06SeedCode_read851 B M (.inl n)

theorem originalU06Seed_matrix851 (i:ι) (r:ℚ) (hr:0<r):
    originalU06AlgebraSeed851 B M (originalU06SeedCode851 (.inr (.inl (i,r))))=(M i).matrix r := by
  rw [originalU06SeedCode_read851]
  simp [originalU06HeatSeedEval851,hr]

theorem originalU06Seed_heat851 (r:ℚ) (hr:0≤r):
    originalU06AlgebraSeed851 B M (originalU06SeedCode851 (.inr (.inr r):OriginalU06HeatSeedIndex851 ι))=
      originalU06HeatOp851 S r:=by
  rw [originalU06SeedCode_read851]
  simp [originalU06HeatSeedEval851,hr]

theorem originalU06Seed_center851 (P:H→L[ℂ]H)
    (hB:∀ n,Commute P (B n))
    (hM:∀ i (r:ℚ),0<r→Commute P ((M i).matrix r))
    (hH:∀ r:ℚ,0≤r→Commute P (originalU06HeatOp851 S r)) (n:ℕ):
    Commute P (originalU06AlgebraSeed851 B M n) := by
  apply originalRNOpRoster_center851
  intro j
  unfold originalU06HeatSeed851
  generalize ((Encodable.decode (α:=OriginalU06HeatSeedIndex851 ι) j).getD (Sum.inl 0))=x
  rcases x with k|(⟨i,r⟩|r)
  · exact hB k
  · by_cases hr:0<r
    · simpa [originalU06HeatSeedEval851,hr] using hM i r hr
    · simp [originalU06HeatSeedEval851,hr,Commute.zero_right]
  · by_cases hr:0≤r
    · simpa [originalU06HeatSeedEval851,hr] using hH r hr
    · simp [originalU06HeatSeedEval851,hr,Commute.zero_right]

#print axioms originalU06SeedCode_read851
#print axioms originalU06Seed_old851
#print axioms originalU06Seed_matrix851
#print axioms originalU06Seed_heat851
#print axioms originalU06Seed_center851
end
end XuGap.NativeSchwartz
