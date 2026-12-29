import XuGap.ActualCentralPartitionGram
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
noncomputable section
open Set MeasureTheory Filter
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (μ:Measure Λ) [IsFiniteMeasure μ]
  (p:Set Λ→H→L[ℂ]H)
  (hμ:∀ A,MeasurableSet A→μ.real A=actualCommonCentralWeight F (p A))

include hμ in
/-- The original μ=‖z_BΩ‖² has density 1 for the Ω diagonal Gram entry.
This pins the selected vacuum normalization before any fiber construction. -/
theorem actualCentralRN_vacuum (g:Λ→ℝ)
    (hg:Integrable g μ)
    (hRead:∀ A,MeasurableSet A→∫ l in A,g l ∂μ=‖p A F.vacuum‖^2):
    g=ᵐ[μ] (fun _=>1):=by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hg (integrable_const 1)
  intro A hA _
  rw [hRead A hA,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ,hμ A hA]
  rfl

omit [CompleteSpace H] [IsFiniteMeasure μ] in
/-- Countably many actual rational word-combination diagonal densities
are simultaneously positive, from the true projected norm. -/
theorem actualCentralRN_nonnegRoster (w:ℕ→H) (g:ℕ→Λ→ℝ)
    (hg:∀ n,Integrable (g n) μ)
    (hRead:∀ n A,MeasurableSet A→∫ l in A,g n l ∂μ=‖p A (w n)‖^2):
    ∀ᵐ l ∂μ,∀ n,0≤g n l:=by
  apply ae_all_iff.2
  intro n
  apply ae_nonneg_of_forall_setIntegral_nonneg (hg n)
  intro A hA _
  rw [hRead n A hA]
  exact sq_nonneg _

omit [CompleteSpace H] [IsFiniteMeasure μ] in
/-- Bounded primitive local norm inequality descends to each diagonal
Gram density on the SAME scalar center measure. -/
theorem actualCentralRN_operatorBound (B:H→L[ℂ]H) (w:ℕ→H)
    (hc:∀ A,MeasurableSet A→Commute (p A) B)
    (g k:ℕ→Λ→ℝ)
    (hg:∀ n,Integrable (g n) μ) (hk:∀ n,Integrable (k n) μ)
    (hRead:∀ n A,MeasurableSet A→∫ l in A,g n l ∂μ=‖p A (w n)‖^2)
    (hReadB:∀ n A,MeasurableSet A→∫ l in A,k n l ∂μ=‖p A (B (w n))‖^2):
    ∀ᵐ l ∂μ,∀ n,k n l≤‖B‖^2*g n l:=by
  apply ae_all_iff.2
  intro n
  have hI:Integrable (fun l=>‖B‖^2*g n l-k n l) μ:=(hg n).const_mul _ |>.sub (hk n)
  have hN:=ae_nonneg_of_forall_setIntegral_nonneg hI ?_
  · filter_upwards [hN] with l h
    exact sub_nonneg.mp h
  intro A hA _
  rw [integral_sub ((hg n).const_mul _).integrableOn (hk n).integrableOn,
    integral_const_mul,hRead n A hA,hReadB n A hA]
  have h:=actualCentralProjection_localBound (p A) B (hc A hA) (w n)
  have h2:(‖p A (B (w n))‖)^2≤(‖B‖*‖p A (w n)‖)^2:=by
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at h2
  exact sub_nonneg.mpr h2

#print axioms XuGap.actualCentralRN_vacuum
#print axioms XuGap.actualCentralRN_nonnegRoster
#print axioms XuGap.actualCentralRN_operatorBound
end XuGap
