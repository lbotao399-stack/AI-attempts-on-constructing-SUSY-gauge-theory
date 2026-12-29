import XuGap.ActualCommonRNSpectralClosureData
import XuGap.ActualCommonRNMomentumRegister
import XuGap.OriginalRNClosureReadOps851
namespace XuGap
noncomputable section
open Set
open scoped CompactlySupported
def originalRNPhysicalMomentumCompact851 (j:Fin 4) (k:ℕ):C_c(FourMomentum,ℂ) where
  toContinuousMap:=⟨fun p=>((component j p):ℂ)*((actualCompactUnit (k+1) p):ℂ),
    (Complex.continuous_ofReal.comp (component_continuous j)).mul
      (Complex.continuous_ofReal.comp (actualCompactUnit (k+1)).continuous)⟩
  hasCompactSupport':=by
    apply HasCompactSupport.intro (isCompact_closedBall (0:FourMomentum) ((k:ℝ)+2))
    intro p hp
    have h:(k:ℝ)+2<‖p‖:=by simpa [Metric.mem_closedBall,dist_zero_right,not_le] using hp
    have hu:actualCompactUnit (k+1) p=0:=by
      change max 0 (min 1 (((k+1:ℕ):ℝ)+1-‖p‖))=0
      rw [Nat.cast_add,Nat.cast_one]
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [hu]
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 (S:JointSpectrum H)
omit [CompleteSpace H] in
theorem originalRNPhysicalMomentumCompact_read851 (j:Fin 4) (k:ℕ):
    S.read (⇑(originalRNPhysicalMomentumCompact851 j k))*S.resolution.band k=actualRNMomentumCol S j k:=by
  unfold actualRNMomentumCol
  change S.read (⇑(originalRNPhysicalMomentumCompact851 j k))*S.read (sliceSymbol k)=_
  rw [←S.mul (actualCompactComplex_bounded _) (slice_bounded _)]
  change _=S.read (momentumSymbol j ((k:ℝ)+1))*S.read (sliceSymbol k)
  rw [←S.mul (momentum_bounded _ _) (slice_bounded _)]
  apply S.congr ((actualCompactComplex_bounded _).product (slice_bounded _)) ((momentum_bounded _ _).product (slice_bounded _))
  intro p hp
  by_cases he:(k=0∨(k:ℝ)<p.1)∧p.1≤(k:ℝ)+1
  · have hs:‖p‖=p.1:=by
      change max ‖p.1‖ ‖p.2‖=p.1
      rw [Real.norm_eq_abs,abs_of_nonneg ((norm_nonneg _).trans hp),max_eq_left hp]
    have hu:actualCompactUnit (k+1) p=1:=by
      change max 0 (min 1 (((k+1:ℕ):ℝ)+1-‖p‖))=1
      rw [hs,Nat.cast_add,Nat.cast_one,min_eq_left (by linarith [he.2]),max_eq_right (by norm_num)]
    simp [originalRNPhysicalMomentumCompact851,hu,sliceSymbol,momentumSymbol,hp,he,he.2]
  · simp [sliceSymbol,he]

variable {D:ℕ→H→L[ℂ]H} {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 {hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range D)}
 (C:ActualRNClosureSpectrum S D v r hMem)
 (hBand:∀ k,OriginalRNReadEq851 D C.R (S.resolution.band k) (C.spectrum.resolution.band k))
include hBand in
theorem originalRNPhysicalMomentumRead851 (j:Fin 4) (k:ℕ):
    OriginalRNReadEq851 D C.R (actualRNMomentumCol S j k) (actualRNMomentumCol C.spectrum j k):=by
  have h:OriginalRNReadEq851 D C.R (S.read (⇑(originalRNPhysicalMomentumCompact851 j k)))
      (C.spectrum.read (⇑(originalRNPhysicalMomentumCompact851 j k))):=⟨_,(C.compact _).symm⟩
  have he:=originalRNReadEq_mul851 D C.R C.mulClosed C.mulLaw h (hBand k)
  rwa [originalRNPhysicalMomentumCompact_read851,originalRNPhysicalMomentumCompact_read851] at he
#print axioms originalRNPhysicalMomentumCompact_read851
#print axioms originalRNPhysicalMomentumRead851
end
end XuGap
