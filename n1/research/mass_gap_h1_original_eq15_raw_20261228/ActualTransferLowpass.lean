import XuGap.NestedShell
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {A : Momentum→Y} {E : ℝ} (b : TransferBand E A)

theorem actualTransfer_double_read (a : RegularBand A) (f d : 𝓢(Momentum,ℂ)) (τ σ : ℝ) :
    Tendsto (fun n=>b.waves.eval n (fun k=>d (σ⁻¹ • k)*f (τ⁻¹ • k)))
      atTop (𝓝 (shellRead d σ (fun x=>b.shift x (shellRead f τ A)))) := by
  have hc (k : Momentum) : Continuous fun x=>offsetPhase k (shellShift σ x) :=
    (offsetPhase_smooth k).continuous.comp (shellShift_cont σ)
  have hi (k : Momentum) : Integrable (fun x=>inverseKernel d x*(offsetPhase k (shellShift σ x)*f (τ⁻¹ • k))) := by
    simp_rw [← mul_assoc]
    exact (phase_times (inverseKernel d).integrable (hc k)
      (fun _=>by simp [offsetPhase,Complex.norm_exp])).mul_const _
  have e := b.waves.test (inverseKernel d).integrable (fun k=>(hc k).mul continuous_const) hi
    (fun n x=>(b.modulated a f τ (shellShift σ x)).2 n)
    (fun x=>(b.modulated a f τ (shellShift σ x)).1)
  simpa only [← mul_assoc,integral_mul_const,shellShift_phase] using e

include b in
theorem actualTransfer_lowpass (a : RegularBand A) (g : 𝓢(Momentum,ℂ)) (τ : ℝ)
    (hg : ∀ k, g k≠0 → ‖k‖≤4) :
    ‖shellRead g τ A‖≤shellCost g*‖shellRead centerTest.test τ A‖ := by
  have eq : shellRead g τ (fun x=>b.shift x (shellRead centerTest.test τ A)) = shellRead g τ A := by
    refine tendsto_nhds_unique (actualTransfer_double_read b a centerTest.test g τ τ) ((b.read g τ).congr' ?_)
    filter_upwards with n
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun c : ℂ=>c • b.waves.coeff n i)
    change g (τ⁻¹ • b.waves.freq n i)=g (τ⁻¹ • b.waves.freq n i)*centerTest.f (τ⁻¹ • b.waves.freq n i)
    by_cases hk : g (τ⁻¹ • b.waves.freq n i)=0
    · rw [hk,zero_mul]
    · have h := centerTest_one (hg _ hk)
      rw [h,mul_one]
  rw [← eq]
  exact shellRead_norm _ _ (fun x=>((b.shift x).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (b.norm x)))

#print axioms XuGap.actualTransfer_double_read
#print axioms XuGap.actualTransfer_lowpass
end XuGap