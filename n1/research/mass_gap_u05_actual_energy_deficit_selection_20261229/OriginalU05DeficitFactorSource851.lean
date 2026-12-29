import XuGap.OriginalU05AnalyticDeficitMoment851

/-! Uniform original Lemma6(a) from actual normalized denominator
and Blaschke factorization, including a zero-free denominator. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped BigOperators
namespace XuGap.NativeSchwartz
variable {q:ℕ} (D F H:ℝ→ℝ) (b:Fin q→ℝ→ℝ) (c:Fin q→ℝ)
 (M V θ B L:ℝ) (hV:0<V) (hθ:0≤θ)
 (hcount:(q:ℝ)/V≤L) (hθL:θ*L≤1/2) (hMeas:Measurable H)
 (hFact:∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1),
   0<F t∧(∀ i,0<b i t)∧D t=F t*∏ i:Fin q,b i t∧
     H t=M-Real.log (D t)/V∧M-Real.log (F t)/V≤B∧
       ∀ i,(b i t)⁻¹≤2/|t-c i|)
 (hBMeas:∀ i,Measurable (fun t=>(b i t)⁻¹^(θ/V)))

include hV hθ hcount hθL hMeas hFact hBMeas in
theorem originalU05DeficitFactorSource851:
    IntegrableOn (fun t=>Real.exp (θ*H t)) (Icc 0 1) volume∧
    (∫ t in Icc (0:ℝ) 1,Real.exp (θ*H t))≤
      Real.exp (θ*B)*(1+(2:ℝ)^((1:ℝ)/2)*(1+∫ t:ℝ,originalU05TwoSidedSingular851 t)):=by
  let μ:=volume.restrict (Icc (0:ℝ) 1)
  haveI:IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top)
  have hA:0≤Real.exp (θ*B):=Real.exp_nonneg _
  have hm:Measurable (fun t=>Real.exp (θ*H t)):=
    Real.continuous_exp.measurable.comp (measurable_const.mul hMeas)
  by_cases hq:q=0
  · subst q
    have hpos:∀ᵐ t ∂μ,‖Real.exp (θ*H t)‖≤Real.exp (θ*B):=by
      filter_upwards [hFact] with t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      have hD:=ht.2.2.1
      simp at hD
      rw [ht.2.2.2.1,hD]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.2.2.2.1 hθ)
    have hi:Integrable (fun t=>Real.exp (θ*H t)) μ:=
      (integrable_const _).mono' hm.aestronglyMeasurable hpos
    refine ⟨hi,?_⟩
    have hmono:=integral_mono_ae hi (integrable_const (Real.exp (θ*B)))
      (hpos.mono fun t ht=>by simpa [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)] using ht)
    rw [integral_const] at hmono
    have hμ:(μ univ).toReal=1:=by unfold μ;rw [Measure.restrict_apply_univ,Real.volume_Icc];norm_num
    change (∫ t,Real.exp (θ*H t) ∂μ)≤_ at hmono
    rw [measureReal_def,hμ,smul_eq_mul,one_mul] at hmono
    have hc:0≤(2:ℝ)^((1:ℝ)/2)*(1+∫ t:ℝ,originalU05TwoSidedSingular851 t):=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by
        have h : 0≤∫ t:ℝ,originalU05TwoSidedSingular851 t := integral_nonneg originalU05TwoSidedSingular_nonneg851
        linarith)
    exact hmono.trans (by rw [mul_add,mul_one];exact le_add_of_nonneg_right (mul_nonneg hA hc))
  · letI:NeZero q:=⟨hq⟩
    have hsmall:(θ/V)*(q:ℝ)≤1/2:=by
      have hm:=mul_le_mul_of_nonneg_left hcount hθ
      exact (by
        calc
          _=θ*((q:ℝ)/V):=by ring
          _≤θ*L:=hm
          _≤1/2:=hθL)
    let A:=fun i t=>(b i t)⁻¹
    have ha:∀ᵐ t ∂μ,∀ i,0<A i t:=hFact.mono fun _ ht i=>inv_pos.mpr (ht.2.1 i)
    have hb:∀ᵐ t ∂μ,∀ i,A i t≤2/|t-c i|:=hFact.mono fun _ ht=>ht.2.2.2.2.2
    have hF:∀ᵐ t ∂μ,Real.exp (θ*H t)≤Real.exp (θ*B)*(∏ i:Fin q,A i t^(θ/V)):=by
      filter_upwards [hFact] with t ht
      rw [ht.2.2.2.1]
      exact originalU05Deficit_factored851 (F t) (D t) M V θ B (fun i=>b i t)
        ht.1 hV hθ ht.2.1 ht.2.2.1 ht.2.2.2.2.1
    exact originalU05AnalyticDeficitMoment851 H hMeas A c (div_nonneg hθ hV.le) hsmall hA ha hb hBMeas hF

#print axioms XuGap.NativeSchwartz.originalU05DeficitFactorSource851
end XuGap.NativeSchwartz
