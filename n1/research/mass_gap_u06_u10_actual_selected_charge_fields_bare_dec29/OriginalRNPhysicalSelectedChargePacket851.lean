import XuGap.OriginalRNPhysicalOriginalBandLaws851
import XuGap.OriginalRNPhysicalSelectedBandLaws851
import XuGap.OriginalRNSelectedGrade851
namespace XuGap
noncomputable section
open Set
open scoped CompactlySupported
variable {H K ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (hGen:∀ j,IsTranslationGenerator S j (F.susy.P j))
variable {D:ℕ→H→L[ℂ]H} {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 {hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range D)}
 (C:ActualRNClosureSpectrum S D v r hMem)
 (hBand:∀ k,OriginalRNReadEq851 D C.R (S.resolution.band k) (C.spectrum.resolution.band k))
 (hCharge:∀ b i k,originalRNPhysicalChargeCol851 S F.susy (hGen 0).cutoff b i k∈closure (range D))
def originalRNPhysicalSelectedChargeFamily851 (b:Bool)(i:Fin 2):ActualRNDiagonalRegister C.spectrum.resolution:=
  originalRNPhysicalSelectedCharge851 S C hBand (originalRNPhysicalChargeRegister851 S F.susy (hGen 0).cutoff b i) (hCharge b i)
local notation "q" => originalRNPhysicalSelectedChargeFamily851 F hGen C hBand hCharge false
local notation "b" => originalRNPhysicalSelectedChargeFamily851 F hGen C hBand hCharge true
theorem originalRNPhysicalSelectedChargeFamily_read851 (e:Bool)(i:Fin 2)(k:ℕ):
    OriginalRNReadEq851 D C.R (originalRNPhysicalChargeCol851 S F.susy (hGen 0).cutoff e i k)
      ((originalRNPhysicalSelectedChargeFamily851 F hGen C hBand hCharge e i).col k):=
  originalRNPhysicalSelectedCharge_read851 S C hBand (originalRNPhysicalChargeRegister851 S F.susy (hGen 0).cutoff e i) (hCharge e i) k
theorem originalRNPhysicalSelectedChargeFamily_laws851:
    ActualRNChargeBandLaws (actualRNMomentumRegister C.spectrum) q b:=
  originalRNPhysicalSelectedBandLaws851 S C hBand (originalRNPhysicalChargeRegister851 S F.susy (hGen 0).cutoff false) (originalRNPhysicalChargeRegister851 S F.susy (hGen 0).cutoff true) (hCharge false) (hCharge true)
    (originalRNPhysicalOriginalBandLaws851 S F.susy (hGen 0).cutoff hGen)
variable (Γ:K→L[ℂ]K) (hΓ:OriginalRNReadEq851 D C.R F.grade.sign Γ)
 (hComm:∀ j,Commute F.grade.sign (S.resolution.band j))
include hΓ hComm in
theorem originalRNPhysicalSelectedChargeFamily_grade851 (e:Bool)(i:Fin 2)(k:ℕ):
    (originalRNPhysicalSelectedChargeFamily851 F hGen C hBand hCharge e i).col k*Γ=
      (-1:ℂ)•(Γ*(originalRNPhysicalSelectedChargeFamily851 F hGen C hBand hCharge e i).col k):=by
  apply originalRNSelectedChargeGrade851 D C.R C.mulClosed C.mulLaw C.smulClosed C.smulLaw F.grade Γ hΓ hComm
    (originalRNPhysicalChargeRegister851 S F.susy (hGen 0).cutoff e i) (originalRNPhysicalSelectedChargeFamily851 F hGen C hBand hCharge e i)
    (originalRNPhysicalSelectedChargeFamily_read851 F hGen C hBand hCharge e i)
    (originalRNPhysicalChargeCol_right851 S F.susy (hGen 0).cutoff e i) _ k
  rw [originalRNPhysicalChargeRegister_act851]
  cases e
  · exact F.oddQ i
  · exact F.oddBar i
#print axioms originalRNPhysicalSelectedChargeFamily_read851
#print axioms originalRNPhysicalSelectedChargeFamily_laws851
#print axioms originalRNPhysicalSelectedChargeFamily_grade851
end
end XuGap
