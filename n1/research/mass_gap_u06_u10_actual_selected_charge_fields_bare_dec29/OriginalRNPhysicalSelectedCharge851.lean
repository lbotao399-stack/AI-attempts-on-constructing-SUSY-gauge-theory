import XuGap.OriginalRNPhysicalMomentumRead851
import XuGap.OriginalRNReadMultiplierNorm851
import XuGap.ActualCommonRNChargeRoster
namespace XuGap
noncomputable section
open Set
open scoped CompactlySupported
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 (S:JointSpectrum H)
variable {D:ℕ→H→L[ℂ]H} {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 {hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range D)}
 (C:ActualRNClosureSpectrum S D v r hMem)
 (hBand:∀ k,OriginalRNReadEq851 D C.R (S.resolution.band k) (C.spectrum.resolution.band k))
 (A:ActualRNDiagonalRegister S.resolution)
 (hA:∀ k,A.col k∈closure (range D))
def originalRNPhysicalSelectedChargeCol851 (k:ℕ):K→L[ℂ]K:=C.R ⟨A.col k,hA k⟩
theorem originalRNPhysicalSelectedChargeCol_read851 (k:ℕ):
    OriginalRNReadEq851 D C.R (A.col k) (originalRNPhysicalSelectedChargeCol851 S C A hA k):=⟨_,rfl⟩
local notation "a" => originalRNPhysicalSelectedChargeCol851 S C A hA
include hBand in
theorem originalRNPhysicalSelectedChargeCol_diag851 (j k:ℕ):
    C.spectrum.resolution.band k*a j=if j=k then a j else 0:=by
  have hh:=originalRNReadEq_mul851 D C.R C.mulClosed C.mulLaw (hBand k)
    (originalRNPhysicalSelectedChargeCol_read851 S C A hA j)
  rw [A.diagonal] at hh
  by_cases h:j=k
  · rw [if_pos h] at hh ⊢
    obtain ⟨_,hh⟩:=hh
    exact hh.symm
  · rw [if_neg h] at hh ⊢
    obtain ⟨_,hh⟩:=hh
    obtain ⟨_,h0⟩:=originalRNReadEq_zero851 D C.R C.smulClosed C.smulLaw
    exact hh.symm.trans h0
def originalRNPhysicalSelectedCharge851:ActualRNDiagonalRegister C.spectrum.resolution where
  col:=a
  m:=A.m
  K:=A.K
  nonneg:=A.nonneg
  bound:=fun j=>(originalRNReadEq_norm851 D C.R C.smulClosed C.smulLaw C.cost
    (originalRNPhysicalSelectedChargeCol_read851 S C A hA j)).trans (A.bound j)
  diagonal:=originalRNPhysicalSelectedChargeCol_diag851 S C hBand A hA
theorem originalRNPhysicalSelectedCharge_read851 (j:ℕ):
    OriginalRNReadEq851 D C.R (A.col j) ((originalRNPhysicalSelectedCharge851 S C hBand A hA).col j):=
  originalRNPhysicalSelectedChargeCol_read851 S C A hA j
#print axioms originalRNPhysicalSelectedChargeCol_read851
#print axioms originalRNPhysicalSelectedChargeCol_diag851
#print axioms originalRNPhysicalSelectedCharge851
#print axioms originalRNPhysicalSelectedCharge_read851
end
end XuGap
