import U13OriginalBareChainCombined

/-! Integrate the actual signed microscopic coefficients through the
literal original BareChain normalized gauge law. Pointwise totalized
integrals are not presumed linear at exceptional terminal U: the
original joint integrability gives the correct common AE read. -/
noncomputable section
namespace XuGap.MagneticGrid
open MeasureTheory Filter
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure)
variable {n m k:ℕ}
local instance (n:ℕ):IsProbabilityMeasure (linkMeasure n):=by unfold linkMeasure; infer_instance

theorem originalBondOutCongrAE944 (w:Bond n m) {f g:Config n→ℝ}
    (h:f=ᵐ[linkMeasure n] g):w.out f=w.out g:=by
  funext V
  unfold Bond.out
  apply integral_congr_ae
  filter_upwards [h] with U hU
  rw [hU]

theorem originalBondOutAddAE944 (w:Bond n m) {f g:Config n→ℝ}
    (hf:Measurable f) (hg:Measurable g)
    (hi:Integrable f (linkMeasure n)) (hj:Integrable g (linkMeasure n)):
    w.out (fun U=>f U+g U)=ᵐ[linkMeasure m] (fun V=>w.out f V+w.out g V):=by
  have h1:∀ᵐ V ∂linkMeasure m,Integrable (fun U=>f U*w.read U V) (linkMeasure n):=
    (joint_integrable w hf hi).prod_left_ae
  have h2:∀ᵐ V ∂linkMeasure m,Integrable (fun U=>g U*w.read U V) (linkMeasure n):=
    (joint_integrable w hg hj).prod_left_ae
  filter_upwards [h1,h2] with V hV hW
  simp only [Bond.out,add_mul,integral_add hV hW]

theorem originalChainOutCongrAE944 (z:Chain n m) {f g:Config n→ℝ}
    (h:f=ᵐ[linkMeasure n] g):z.out f=ᵐ[linkMeasure m] z.out g:=by
  induction z with
  | stay=>simpa only [Chain.out] using h
  | step z w ih=>
    rw [Chain.out,Chain.out,originalBondOutCongrAE944 w ih]

theorem originalChainOutAddAE944 (z:Chain n m) {f g:Config n→ℝ}
    (hf:Measurable f) (hg:Measurable g)
    (hi:Integrable f (linkMeasure n)) (hj:Integrable g (linkMeasure n)):
    z.out (fun U=>f U+g U)=ᵐ[linkMeasure m] (fun V=>z.out f V+z.out g V):=by
  induction z with
  | stay=>simp [Chain.out]
  | step z w ih=>
    rw [Chain.out,Chain.out,Chain.out,originalBondOutCongrAE944 w ih]
    exact originalBondOutAddAE944 w (chain_integral z f hf hi).1
      (chain_integral z g hg hj).1 (chain_integral z f hf hi).2.1
      (chain_integral z g hg hj).2.1

theorem originalBondOutNorm944 (w:Bond n m) (f:Config n→ℝ) (V:Config m):
    |w.out f V|≤w.out (fun U=>|f U|) V:=by
  unfold Bond.out
  have h:=norm_integral_le_integral_norm (fun U:Config n=>f U*w.read U V) (μ:=linkMeasure n)
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (w.pos _ _)] using h

theorem originalChainOutL1_944 (z:Chain n m) (f:Config n→ℝ)
    (hf:Measurable f) (hi:Integrable f (linkMeasure n)):
    (∫ V,|z.out f V| ∂linkMeasure m)≤∫ U,|f U| ∂linkMeasure n:=by
  induction z with
  | stay=>simp [Chain.out]
  | step z w ih=>
    have H:=chain_integral z f hf hi
    rw [Chain.out]
    calc
      _≤∫ V,w.out (fun U=>|z.out f U|) V ∂linkMeasure _ :=
        integral_mono (out_integrable w H.1 H.2.1).abs
          (out_integrable w H.1.abs H.2.1.abs) (originalBondOutNorm944 w _)
      _=∫ U,|z.out f U| ∂linkMeasure _:=out_mass w H.1.abs H.2.1.abs
      _≤_:=ih

#print axioms originalBondOutCongrAE944
#print axioms originalBondOutAddAE944
#print axioms originalChainOutCongrAE944
#print axioms originalChainOutAddAE944
#print axioms originalBondOutNorm944
#print axioms originalChainOutL1_944
end XuGap.MagneticGrid
