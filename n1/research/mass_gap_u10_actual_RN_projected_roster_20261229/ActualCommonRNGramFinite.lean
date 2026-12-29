import XuGap.ActualCommonCentralRNGram
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace BigOperators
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

def actualCommonRNGramQuad (w:ℕ→H) {n:ℕ} (a:Fin n→ℂ) (l:Λ):ℂ:=
  ∑ i,∑ j, star (a i)*a j*actualCommonCentralRNGram p P (w i) (w j) l

theorem actualCommonRNGramQuad_integrable (w:ℕ→H) {n:ℕ} (a:Fin n→ℂ):
    Integrable (actualCommonRNGramQuad p P w a) (actualCommonCenterMeasure p P):=by
  unfold actualCommonRNGramQuad
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  exact (actualCommonCentralRNGram_integrable p P (w i) (w j)).const_mul _

include hDense hGround hTrans in
theorem actualCommonRNGramQuad_read (w:ℕ→H) {n:ℕ} (a:Fin n→ℂ) (A:Set Λ) (hA:MeasurableSet A):
    ∫ l in A,actualCommonRNGramQuad p P w a l ∂actualCommonCenterMeasure p P=
      ⟪p A (∑ i,a i•w i),p A (∑ i,a i•w i)⟫_ℂ:=by
  classical
  unfold actualCommonRNGramQuad
  have hi (i j:Fin n):IntegrableOn (fun l=>star (a i)*a j*actualCommonCentralRNGram p P (w i) (w j) l)
      A (actualCommonCenterMeasure p P):=
    ((actualCommonCentralRNGram_integrable p P (w i) (w j)).const_mul _).integrableOn
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hi i j))]
  simp_rw [integral_finset_sum _ (fun j _=>hi _ j),integral_const_mul,
    actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ A hA,
    map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change star (a i)*a j*⟪p A (w i),p A (w j)⟫_ℂ=star (a i)*(a j*⟪p A (w i),p A (w j)⟫_ℂ)
  exact mul_assoc _ _ _

include hDense hGround hTrans in
theorem actualCommonRNGramQuad_ae (w:ℕ→H) {n:ℕ} (a:Fin n→ℂ):
    actualCommonRNGramQuad p P w a=ᵐ[actualCommonCenterMeasure p P]
      (fun l=>(actualCommonCentralRN p P (∑ i,a i•w i) l:ℂ)):=by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (actualCommonRNGramQuad_integrable p P w a)
    (actualCommonCentralRN_integrable p P _).ofReal
  intro A hA _
  rw [actualCommonRNGramQuad_read p P hDense hGround hTrans w a A hA]
  have hcast:=integral_complex_ofReal (μ:=(actualCommonCenterMeasure p P).restrict A)
    (f:=actualCommonCentralRN p P (∑ i,a i•w i))
  calc
    _ = (‖p A (∑ i,a i•w i)‖^2:ℂ) := inner_self_eq_norm_sq_to_K _
    _ = (∫ l in A,actualCommonCentralRN p P (∑ i,a i•w i) l ∂actualCommonCenterMeasure p P:ℝ) := by
      rw [actualCommonCentralRN_read p P hDense hGround hTrans _ A hA,Complex.ofReal_pow]
    _ = _ := hcast.symm

#print axioms XuGap.actualCommonRNGramQuad_integrable
#print axioms XuGap.actualCommonRNGramQuad_read
#print axioms XuGap.actualCommonRNGramQuad_ae
end XuGap
