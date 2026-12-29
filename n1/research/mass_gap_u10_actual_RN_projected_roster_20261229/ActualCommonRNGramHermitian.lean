import XuGap.ActualCommonRNGramPSD
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include hDense hGround hTrans in
theorem actualCommonRNGram_hermitian (w:ℕ→H):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,∀ i j:ℕ,
      conj (actualCommonCentralRNGram p P (w i) (w j) l)=
      actualCommonCentralRNGram p P (w j) (w i) l:=by
  apply ae_all_iff.2
  intro i
  apply ae_all_iff.2
  intro j
  have hI:Integrable (fun l=>conj (actualCommonCentralRNGram p P (w i) (w j) l)) (actualCommonCenterMeasure p P):=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (actualCommonCentralRNGram_integrable p P (w i) (w j))
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hI (actualCommonCentralRNGram_integrable p P (w j) (w i))
  intro A hA _
  rw [integral_conj,actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ A hA,
    actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ A hA,inner_conj_symm]

include hDense hGround hTrans in
theorem actualCommonRNGram_diagonal (u:H):
    actualCommonCentralRNGram p P u u=ᵐ[actualCommonCenterMeasure p P]
      (fun l=>(actualCommonCentralRN p P u l:ℂ)):=by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (actualCommonCentralRNGram_integrable p P u u)
    (actualCommonCentralRN_integrable p P u).ofReal
  intro A hA _
  rw [actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ A hA]
  have hcast:=integral_complex_ofReal (μ:=(actualCommonCenterMeasure p P).restrict A)
    (f:=actualCommonCentralRN p P u)
  calc
    _ = (‖p A u‖^2:ℂ) := inner_self_eq_norm_sq_to_K _
    _ = (∫ l in A,actualCommonCentralRN p P u l ∂actualCommonCenterMeasure p P:ℝ) := by
      rw [actualCommonCentralRN_read p P hDense hGround hTrans _ A hA,Complex.ofReal_pow]
    _ = _ := hcast.symm

include hDense hGround hTrans in
theorem actualCommonRNGram_vacuum_normalized:
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      actualCommonCentralRNGram p P (F.vacuum:H) F.vacuum l=1:=by
  filter_upwards [actualCommonRNGram_diagonal p P hDense hGround hTrans F.vacuum,
    actualCommonCentralRN_normalized p P hDense hGround hTrans] with l h1 h2
  change actualCommonCentralRNGram p P (F.vacuum:H) F.vacuum l=
    (actualCommonCentralRN p P (F.vacuum:H) l:ℂ) at h1
  change actualCommonCentralRN p P (F.vacuum:H) l=1 at h2
  rw [h1,h2,Complex.ofReal_one]

#print axioms XuGap.actualCommonRNGram_hermitian
#print axioms XuGap.actualCommonRNGram_diagonal
#print axioms XuGap.actualCommonRNGram_vacuum_normalized
end XuGap
