import XuGap.OriginalRNPhysicalBasisSelectedFields851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped CompactlySupported BigOperators
variable {H K W J I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [AddCommGroup W] [Module ℂ W] [Encodable J] [Encodable I]
 (L:I→Momentum→Momentum) {S:JointSpectrum H}
 (F:ContinuumFields S.resolution (Bool×W)) (B:ℕ→H→L[ℂ]H)
 (M:Bool×W→OriginalU06HeatFamily851 S) (b:J→Bool×W)
variable {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 (C:ActualRNClosureSpectrum S (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))) v r
 (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 L B (M ∘ b))))
 (hRead:∀ n,OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))) C.R
    (S.read (originalRNPhysicalCutFamily851 L n)) (C.spectrum.read (originalRNPhysicalCutFamily851 L n)))
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
 (hGen:∀ j,IsTranslationGenerator S j (F.susy.P j))
 (hCharge:∀ e i k,originalRNPhysicalChargeCol851 S F.susy (hGen 0).cutoff e i k∈
    closure (range (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b)))))
 (nΓ:ℕ) (hΓ:B nΓ=F.grade.sign)
 (hU:∀ x,Commute F.grade.sign (S.U x))
 (Ω:C.spectrum.resolution.smooth) (hΩ:‖(Ω:K)‖=1)
 (hEven:originalRNPhysicalBasisGrade851 L B M b C F nΓ hΓ Ω=Ω)
local notation "D0" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))
local notation "hOld" => originalRNPhysicalCutReadOld851 L S C.spectrum D0 C.R hRead
local notation "hBand" => originalRNPhysicalReadBand851 L S C.spectrum D0 C.R hOld
local notation "R0" => originalRNPhysicalBasisContinuum851 L B M b C hRead F hM hLin
local notation "Γ" => originalRNPhysicalBasisGrade851 L B M b C F nΓ hΓ
local notation "Q" => originalRNPhysicalSelectedChargeFamily851 F hGen C hBand hCharge false
local notation "Bar" => originalRNPhysicalSelectedChargeFamily851 F hGen C hBand hCharge true
local notation "hS" => originalRNPhysicalSelectedChargeFamily_laws851 F hGen C hBand hCharge
local notation "hC" => originalRNPhysicalBasisGrade_comm851 L B M b C hRead F nΓ hΓ hU
local notation "hI" => originalRNPhysicalBasisGrade_inv851 L B M b C hRead F nΓ hΓ
local notation "hA" => originalRNPhysicalBasisGrade_adj851 L B M b C F nΓ hΓ
local notation "hT" => originalRNPhysicalBasisGrade_read851 L B M b C F nΓ hΓ
local notation "hQ" => originalRNPhysicalSelectedChargeFamily_grade851 F hGen C hBand hCharge Γ hT
  (fun j=>actualSectorsReadComm S F.grade.sign hU (slice_bounded j)) false
local notation "hBar" => originalRNPhysicalSelectedChargeFamily_grade851 F hGen C hBand hCharge Γ hT
  (fun j=>actualSectorsReadComm S F.grade.sign hU (slice_bounded j)) true
local notation "hHom" => originalRNPhysicalBasisGrade_hom851 L B M b C hRead F hM hLin nΓ hΓ hU
local notation "F0" => originalRNPhysicalBasisSelectedFields851 L F B M b C hRead hM hLin hGen hCharge nΓ hΓ hU Ω hΩ hEven
local notation "N" => originalRNPhysicalBasisActualHeat851 L B M b C hRead F hM hLin
omit [AddCommGroup W] [Module ℂ W] in
theorem originalRNPhysicalBasisSelectedFields_act851 (i:Bool×W)(f:SpaceTest):
    ((F0).smear i f).act=(originalU06RNFullRegister851 (N i) f).act:=rfl
omit [AddCommGroup W] [Module ℂ W] in
theorem originalRNPhysicalBasisSelectedFields_vacuum851: (F0).vacuum=Ω:=rfl
omit [AddCommGroup W] [Module ℂ W] in
theorem originalRNPhysicalBasisSelectedFields_grade851: (F0).grade.sign=Γ:=rfl
#print axioms originalRNPhysicalBasisSelectedFields_act851
#print axioms originalRNPhysicalBasisSelectedFields_vacuum851
#print axioms originalRNPhysicalBasisSelectedFields_grade851
end
end XuGap.NativeSchwartz
