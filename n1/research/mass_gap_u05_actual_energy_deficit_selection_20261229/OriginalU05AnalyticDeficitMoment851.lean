import XuGap.OriginalU05DeficitMoment851
import XuGap.OriginalU05ShiftedSingular851

/-! Uniform exponential moment of the original normalized analytic
deficit from its literal Blaschke zero factorization. The remaining
analytic input is the actual factorization and normalized F bound. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped BigOperators
namespace XuGap.NativeSchwartz

theorem originalU05ZeroSingular_sqrt851 (a:ℝ):
    IntegrableOn (fun t:ℝ=>(2/|t-a|)^((1:ℝ)/2)) (Icc 0 1) volume ∧
    (∫ t in Icc (0:ℝ) 1,(2/|t-a|)^((1:ℝ)/2))≤
      (2:ℝ)^((1:ℝ)/2)*(1+∫ t:ℝ,originalU05TwoSidedSingular851 t):=by
  obtain ⟨hi,hb⟩:=originalU05ShiftedSingular_bound851 a
  have he (t:ℝ):(2/|t-a|)^((1:ℝ)/2)=
      (2:ℝ)^((1:ℝ)/2)*|t-a|^(-(1:ℝ)/2):=by
    rw [Real.div_rpow (by norm_num) (abs_nonneg _) _,show -(1:ℝ)/2=-(1/2) by ring,
      Real.rpow_neg (abs_nonneg _),div_eq_mul_inv]
  simp_rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (by norm_num) _)

theorem originalU05Deficit_factored851 {q:ℕ} (F D M V θ B:ℝ)
    (b:Fin q→ℝ) (hF:0<F) (_hV:0<V) (hθ:0≤θ)
    (hb:∀ i,0<b i)
    (hD:D=F*∏ i:Fin q,b i)
    (hNorm:M-Real.log F/V≤B):
    Real.exp (θ*(M-Real.log D/V))≤Real.exp (θ*B)*(∏ i:Fin q,(b i)⁻¹^(θ/V)):=by
  have hprod:0<∏ i:Fin q,b i:=Finset.prod_pos (fun i _=>hb i)
  rw [hD,Real.log_mul hF.ne' hprod.ne',Real.log_prod _ _ (fun i _=>(hb i).ne')]
  have hex:θ*(M-(Real.log F+∑ i:Fin q,Real.log (b i))/V)=
      θ*(M-Real.log F/V)+(∑ i:Fin q,Real.log ((b i)⁻¹)*(θ/V)):=by
    simp_rw [Real.log_inv,neg_mul,Finset.sum_neg_distrib,←Finset.sum_mul]
    ring
  rw [hex,Real.exp_add,Real.exp_sum]
  have hp:(∏ i:Fin q,Real.exp (Real.log ((b i)⁻¹)*(θ/V)))=
      ∏ i:Fin q,(b i)⁻¹^(θ/V):=by
    apply Finset.prod_congr rfl
    intro i _
    exact (Real.rpow_def_of_pos (inv_pos.mpr (hb i)) _).symm
  rw [hp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hNorm hθ))
    (Finset.prod_nonneg fun i _=>Real.rpow_nonneg (inv_nonneg.mpr (hb i).le) _)

variable (H:ℝ→ℝ) (hMeas:Measurable H) {q:ℕ} [NeZero q]
 (a:Fin q→ℝ→ℝ) (c:Fin q→ℝ) {θ α A:ℝ}
 (hθ:0≤θ) (hα:0≤α) (hsmall:α*(q:ℝ)≤1/2) (hA:0≤A)
 (ha:∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1),∀ i,0<a i t)
 (hb:∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1),∀ i,a i t≤2/|t-c i|)
 (hm:∀ i,Measurable (fun t=>a i t^α))
 (hf:∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1),
    Real.exp (θ*H t)≤A*(∏ i:Fin q,a i t^α))

include hMeas hα hsmall hA ha hb hm hf in
theorem originalU05AnalyticDeficitMoment851:
    IntegrableOn (fun t=>Real.exp (θ*H t)) (Icc 0 1) volume ∧
      (∫ t in Icc (0:ℝ) 1,Real.exp (θ*H t))≤
        A*(1+(2:ℝ)^((1:ℝ)/2)*(1+∫ t:ℝ,originalU05TwoSidedSingular851 t)):=by
  let μ:=volume.restrict (Icc (0:ℝ) 1)
  haveI:IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top)
  let B:=fun i t=>2/|t-c i|
  obtain ⟨hi,hI⟩:=originalU05Blaschke_moment851 μ a B hα hsmall ha hb hm
    (fun i=>(originalU05ZeroSingular_sqrt851 (c i)).1)
    (fun i=>(originalU05ZeroSingular_sqrt851 (c i)).2)
  have hmeas:Measurable (fun t=>Real.exp (θ*H t)):=
    Real.continuous_exp.measurable.comp (measurable_const.mul hMeas)
  have hReal:∀ᵐ t ∂μ,‖Real.exp (θ*H t)‖≤A*∏ i:Fin q,a i t^α:=by
    filter_upwards [hf] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact ht
  have hInt:Integrable (fun t=>Real.exp (θ*H t)) μ:=
    (hi.const_mul A).mono' hmeas.aestronglyMeasurable hReal
  refine ⟨hInt,?_⟩
  have h:=integral_mono_ae hInt (hi.const_mul A) hf
  rw [integral_const_mul] at h
  have hμ:(μ univ).toReal=1:=by unfold μ;rw [Measure.restrict_apply_univ,Real.volume_Icc];norm_num
  rw [hμ] at hI
  exact h.trans (mul_le_mul_of_nonneg_left hI hA)

#print axioms XuGap.NativeSchwartz.originalU05ZeroSingular_sqrt851
#print axioms XuGap.NativeSchwartz.originalU05Deficit_factored851
#print axioms XuGap.NativeSchwartz.originalU05AnalyticDeficitMoment851
end XuGap.NativeSchwartz
