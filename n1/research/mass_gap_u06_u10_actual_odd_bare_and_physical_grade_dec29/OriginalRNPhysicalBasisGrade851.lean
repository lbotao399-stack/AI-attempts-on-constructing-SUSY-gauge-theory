import XuGap.OriginalRNPhysicalBasisContinuum851
import XuGap.OriginalRNPhysicalOldCode851
import XuGap.OriginalRNSelectedGradeHermitian851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped CompactlySupported BigOperators
variable {H K ι J I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 [Encodable J] [Encodable I] (L:I→Momentum→Momentum) {S:JointSpectrum H}
 (B:ℕ→H→L[ℂ]H) (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
variable {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 (C:ActualRNClosureSpectrum S (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))) v r
 (actualCompleteSpectralReal_mem S (originalRNPhysicalHeatSeed851 L B (M ∘ b))))
 (hRead:∀ n,OriginalRNReadEq851 (actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))) C.R
    (S.read (originalRNPhysicalCutFamily851 L n)) (C.spectrum.read (originalRNPhysicalCutFamily851 L n)))
 (F:ContinuumFields S.resolution ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
 (nΓ:ℕ) (hΓ:B nΓ=F.grade.sign)
 (hU:∀ x,Commute F.grade.sign (S.U x))
local notation "D0" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 L B (M ∘ b))
local notation "hOld" => originalRNPhysicalCutReadOld851 L S C.spectrum D0 C.R hRead
local notation "N" => originalRNPhysicalBasisActualHeat851 L B M b C hRead F hM hLin
def originalRNPhysicalBasisGrade851:K→L[ℂ]K:=
  C.R ⟨F.grade.sign,subset_closure ⟨originalRNPhysicalOldCode851 J I nΓ,
      (originalRNPhysicalOldRead851 L B (M ∘ b) nΓ).trans hΓ⟩⟩
theorem originalRNPhysicalBasisGrade_read851 :
    OriginalRNReadEq851 D0 C.R F.grade.sign (originalRNPhysicalBasisGrade851 L B M b C F nΓ hΓ):=
  ⟨_,rfl⟩
local notation "Γ" => originalRNPhysicalBasisGrade851 L B M b C F nΓ hΓ
local notation "hT" => originalRNPhysicalBasisGrade_read851 L B M b C F nΓ hΓ
include hRead hU in
theorem originalRNPhysicalBasisGrade_comm851 (j:ℕ): Commute Γ (C.spectrum.resolution.band j):=
  originalRNSelectedGradeComm851 D0 C.R C.mulClosed C.mulLaw C.smulClosed C.smulLaw F.grade Γ hT
    (originalRNPhysicalReadBand851 L S C.spectrum D0 C.R hOld)
    (fun j=>actualSectorsReadComm S F.grade.sign hU (slice_bounded j)) j
theorem originalRNPhysicalBasisGrade_adj851: ContinuousLinearMap.adjoint Γ=Γ:=
  originalRNSelectedGradeHermitian851 D0 C.R C.starClosed C.starLaw F.grade Γ hT
include hRead in
theorem originalRNPhysicalBasisGrade_inv851 (z:K):Γ (Γ z)=z:=by
  apply originalRNSelectedGradeInv851 D0 C.R C.mulClosed C.mulLaw F.grade Γ hT _ z
  have he:=originalRNPhysicalReadHeat851 L S C.spectrum D0 C.R hOld 0 (by norm_num)
  simpa [originalU06HeatOp_zero851] using he
include hU in
theorem originalRNPhysicalBasisGrade_hom851 (i:ι) (f:SpaceTest) (k:ℕ):
    ((originalRNPhysicalBasisContinuum851 L B M b C hRead F hM hLin).forward i f).cols k*Γ=
      actualRNFieldParityScalar (F.parity i)•(Γ*((originalRNPhysicalBasisContinuum851 L B M b C hRead F hM hLin).forward i f).cols k):=
  originalRNSelectedFieldGrade851 D0 C.R C.mulClosed C.mulLaw C.smulClosed C.smulLaw
    F.grade Γ hT (fun j=>actualSectorsReadComm S F.grade.sign hU (slice_bounded j))
    (originalU06RNFullRegister851 (M i) f) (originalU06RNFullRegister851 (N i) f)
    (originalRNPhysicalBasisFieldRead851 L B M b C hRead F hM hLin i f)
    (originalU06RNFullSupport851 (M i) f) (F.parity i)
    (fun z=>by rw [originalU06RNFullRegister_act851,←hM]; exact F.odd_even i f z) k
#print axioms originalRNPhysicalBasisGrade_read851
#print axioms originalRNPhysicalBasisGrade_comm851
#print axioms originalRNPhysicalBasisGrade_adj851
#print axioms originalRNPhysicalBasisGrade_inv851
#print axioms originalRNPhysicalBasisGrade_hom851
end
end XuGap.NativeSchwartz
