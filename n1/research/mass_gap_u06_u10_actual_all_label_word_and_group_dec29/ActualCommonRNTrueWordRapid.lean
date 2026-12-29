import XuGap.ActualCommonRNWeightedDensity
import XuGap.ActualCommonRNSpectralStrong
import Mathlib.Analysis.PSeries
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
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
  (w:ℕ→H)
omit [CompleteSpace H] in
theorem actualOriginalRapid_summable (v:H) (hv:S.resolution.Rapid v) (m:ℕ):
    Summable (fun j:ℕ=>‖(((1+(j:ℝ))^m:ℝ):ℂ)• S.resolution.band j v‖^2):=by
  obtain ⟨C,hC⟩:=hv (m+1)
  have hC0:0≤C:=(mul_nonneg (by positivity) (norm_nonneg _)).trans (hC 0)
  have hs:Summable (fun j:ℕ=>C^2*(1/((j:ℝ)+1)^2)):=by
    have h:=Real.summable_one_div_nat_pow.mpr (by norm_num:1<(2:ℕ))
    have h':Summable (fun j:ℕ=>1/(((j+1:ℕ):ℝ)^2)):=(summable_nat_add_iff 1).2 h
    simpa using h'.mul_left (C^2)
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) _ hs
  intro j
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hj: (1+(j:ℝ))^m*‖S.resolution.band j v‖≤C/(1+(j:ℝ)):=by
    apply (le_div_iff₀ (by positivity)).2
    simpa only [pow_succ,mul_assoc,mul_comm (‖S.resolution.band j v‖) (1+(j:ℝ))] using hC j
  have hsq:=pow_le_pow_left₀ (by positivity :0≤(1+(j:ℝ))^m*‖S.resolution.band j v‖) hj 2
  simpa only [div_pow,div_eq_mul_inv,mul_pow,inv_pow,one_mul,add_comm (1:ℝ)] using hsq
include hDense hGround hTrans in
theorem actualRNTrueWordRapid_ae (a:ℕ→ℕ) (b:ℕ→ℕ→ℕ)
    (hRapid:∀ i,S.resolution.Rapid (w (a i)))
    (hBand:∀ j i,w (b j i)=S.resolution.band j (w (a i))):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∀ J:JointSpectrum (actualGramFiber G h.1 h.2),
        (∀ j i,J.resolution.band j (actualGramFiberBasis G h.1 h.2 (a i))=
          actualGramFiberBasis G h.1 h.2 (b j i))→
        ∀ i,J.resolution.Rapid (actualGramFiberBasis G h.1 h.2 (a i)):=by
  have ht:=ae_all_iff.2 (fun i=>ae_all_iff.2 (fun m=>actualRNSummableDensity_ae p P hDense hGround hTrans
    (fun j=>(((1+(j:ℝ))^m:ℝ):ℂ)•S.resolution.band j (w (a i))) (actualOriginalRapid_summable _ (hRapid i) m)))
  have hs:=ae_all_iff.2 (fun i=>ae_all_iff.2 (fun m:ℕ=>ae_all_iff.2 (fun j:ℕ=>
    actualRNRealScaleDensity_ae p P hDense hGround hTrans (S.resolution.band j (w (a i))) ((1+(j:ℝ))^m))))
  have hd:=ae_all_iff.2 (fun n=>actualCommonRNGram_diagonal p P hDense hGround hTrans (w n))
  filter_upwards [ht,hs,hd] with l hl hscale hdiag
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  intro J hJ i m
  let d:=fun j:ℕ=>(1+(j:ℝ))^m*‖J.resolution.band j (actualGramFiberBasis G h.1 h.2 (a i))‖
  have he (j:ℕ):d j ^2=actualCommonCentralRN p P ((((1+(j:ℝ))^m:ℝ):ℂ)•S.resolution.band j (w (a i))) l:=by
    rw [hscale i m j]
    dsimp [d]
    rw [hJ,mul_pow,←hBand]
    congr 1
    have hb:=actualGramFiberBasis_read G h.1 h.2 (b j i) (b j i)
    rw [inner_self_eq_norm_sq_to_K] at hb
    dsimp [G] at hb
    rw [hdiag (b j i)] at hb
    exact_mod_cast hb
  have hLim:Tendsto (fun j=>d j ^2) atTop (𝓝 0):=by simpa only [he] using hl i m
  have hD:Tendsto d atTop (𝓝 0):=by
    have hh:=Real.continuous_sqrt.continuousAt.tendsto.comp hLim
    have hEq (j:ℕ):Real.sqrt (d j^2)=d j:=Real.sqrt_sq (by dsimp [d];positivity)
    simpa only [Function.comp_def,hEq,Real.sqrt_zero] using hh
  obtain ⟨C,hC⟩:=(Metric.isBounded_iff_subset_closedBall (0:ℝ)).1 (Metric.isBounded_range_of_tendsto d hD)
  refine ⟨C,fun j=>?_⟩
  have hCj:=hC (mem_range_self j)
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤d j by dsimp [d];positivity)] at hCj
  exact hCj
#print axioms XuGap.actualOriginalRapid_summable
#print axioms XuGap.actualRNTrueWordRapid_ae
end XuGap
