import XuGap.ActualCommonRNSpectralRiesz
import XuGap.ActualCommonRNSpectralCompactCost
noncomputable section
open Set MeasureTheory Topology Filter
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)
 (R:closure (range B)→K→L[ℂ]K)
 (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))
 (hA:∀ x y:closure (range B), (x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
 (hAR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hA x y⟩=R x+R y)
 (hC:∀ c:ℂ,∀ x:closure (range B),c•(x:H→L[ℂ]H)∈closure (range B))
 (hCR:∀ c:ℂ,∀ x:closure (range B),R ⟨c•(x:H→L[ℂ]H),hC c x⟩=c•R x)
 (hM:∀ x y:closure (range B), (x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
 (hMR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hM x y⟩=R x*R y)
 (hS:∀ x:closure (range B), star (x:H→L[ℂ]H)∈closure (range B))
 (hSR:∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),hS x⟩=star (R x))


include hMR hSR in
/-- Monotone compact approximate unit with the actual selected strong limit
identifies total mass of the constructed Riesz measure, not an assumption. -/
theorem actualSelectedCompactMeasure_mass (v:K) (c:ℕ→(C_c(FourMomentum,ℝ)))
    (hPos:∀ n p,0≤c n p) (hMono:Monotone fun n p=>ENNReal.ofReal (c n p))
    (hSup:∀ p,(⨆ n,ENNReal.ofReal (c n p))=1)
    (σ:ℕ→ℕ) (hσ:Tendsto σ atTop atTop)
    (hStrong:Tendsto (fun n=>actualCompactSelectedRead S B R hMem (c (σ n)) v) atTop (𝓝 v)):
    actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v univ=
      ENNReal.ofReal (‖v‖^2):=by
  let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  letI : μ.Regular := by
    dsimp [μ,actualSelectedCompactMeasure,RealRMK.rieszMeasure]
    infer_instance
  letI : IsFiniteMeasureOnCompacts μ:=inferInstance
  have hmeas (n:ℕ):Measurable (fun p=>ENNReal.ofReal (c n p)):=ENNReal.continuous_ofReal.measurable.comp (c n).continuous.measurable
  have he (n:ℕ):(∫⁻ p,ENNReal.ofReal (c n p) ∂μ)=
    ENNReal.ofReal (⟪v,actualCompactSelectedRead S B R hMem (c n) v⟫_ℂ).re:=by
    rw [←ofReal_integral_eq_lintegral_ofReal]
    · rw [actualSelectedCompactMeasure_read]
    · change Integrable (c n:FourMomentum→ℝ) μ
      exact (c n).continuous.integrable_of_hasCompactSupport (c n).hasCompactSupport
    · exact Eventually.of_forall (hPos n)
  have hsup: (∫⁻ p,(⨆ n,ENNReal.ofReal (c n p)) ∂μ)=μ univ:=by
    simp_rw [hSup]
    simp
  have hm:=lintegral_iSup (μ:=μ) hmeas hMono
  rw [hsup] at hm
  simp_rw [he] at hm
  have hlim:Tendsto (fun n=>ENNReal.ofReal (⟪v,actualCompactSelectedRead S B R hMem (c (σ n)) v⟫_ℂ).re) atTop (𝓝 (ENNReal.ofReal (‖v‖^2))):=by
    have ht:Continuous (fun z:K=>ENNReal.ofReal (⟪v,z⟫_ℂ).re):=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have e:=ht.continuousAt.tendsto.comp hStrong
    have hv: (⟪v,v⟫_ℂ).re=‖v‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) v
    simpa [hv,Function.comp_def] using e
  have hmmono:Monotone (fun n=>ENNReal.ofReal (⟪v,actualCompactSelectedRead S B R hMem (c n) v⟫_ℂ).re):=by
    intro n m hnm
    change ENNReal.ofReal (⟪v,actualCompactSelectedRead S B R hMem (c n) v⟫_ℂ).re≤
      ENNReal.ofReal (⟪v,actualCompactSelectedRead S B R hMem (c m) v⟫_ℂ).re
    rw [←he,←he]
    exact lintegral_mono (hMono hnm)
  have hlim2:=tendsto_atTop_iSup hmmono
  exact hm.trans (tendsto_nhds_unique (hlim2.comp hσ) hlim)

#print axioms XuGap.actualSelectedCompactMeasure_mass
end XuGap
