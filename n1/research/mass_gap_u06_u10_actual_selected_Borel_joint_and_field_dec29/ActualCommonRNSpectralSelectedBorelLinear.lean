import XuGap.ActualCommonRNSpectralSelectedBorelVector
import XuGap.ActualCommonRNSpectralSharedLpApprox
import XuGap.ActualCommonRNSpectralCompactLpLinear
import XuGap.ActualCommonRNSpectralCompactComplexLinear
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






variable (hMass:∀ v:K,actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v univ=ENNReal.ofReal (‖v‖^2))
include hMR hSR in
theorem actualSelectedBorelVector_approx (v:K) (f:FourMomentum→ℂ) (hf:BoundedSymbol f)
    (c:ℕ→(C_c(FourMomentum,ℂ))):
    let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
    letI:μ.Regular:=by dsimp [μ,actualSelectedCompactMeasure,RealRMK.rieszMeasure];infer_instance
    Tendsto (fun n=>actualCompactToLp μ (c n)) atTop
      (𝓝 ((actualSelectedBoundedMemLp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf).toLp f))→
    Tendsto (fun n=>actualCompactSelectedComplexRead S B R hMem hA hC (c n) v) atTop
      (𝓝 (actualSelectedBorelVector S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf)):=by
  dsimp only
  intro hc
  let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  letI:μ.Regular:=by dsimp [μ,actualSelectedCompactMeasure,RealRMK.rieszMeasure];infer_instance
  let L:=actualSelectedSpectralLp S B R hMem hA hAR hC hCR hM hMR hS hSR v
  have hi:=actualSelectedSpectralLp_isometry S B R hMem hA hAR hC hCR hM hMR hS hSR v
  have hRead:∀ g:C_c(FourMomentum,ℂ),L (actualCompactToLp μ g)=actualCompactSelectedComplexRead S B R hMem hA hC g v:=
    (Classical.choose_spec (actualSelectedSpectralLp_linear S B R hMem hA hAR hC hCR hM hMR hS hSR v)).2
  have ht:=hi.continuous.continuousAt.tendsto.comp hc
  change Tendsto (fun n=>L (actualCompactToLp μ (c n))) atTop (𝓝 (actualSelectedBorelVector S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf)) at ht
  simpa only [hRead] using ht

include hMR hSR in
theorem actualSelectedBorelVector_add (u v:K) (f:FourMomentum→ℂ) (hf:BoundedSymbol f):
    actualSelectedBorelVector S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (u+v) f hf=
    actualSelectedBorelVector S B R hMem hA hAR hC hCR hM hMR hS hSR hMass u f hf+
    actualSelectedBorelVector S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf:=by
  let μ:=fun v:K=>actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  letI reg (x:K):(μ x).Regular:=by
    dsimp [μ,actualSelectedCompactMeasure,RealRMK.rieszMeasure]
    infer_instance
  letI fin (x:K):IsFiniteMeasure (μ x):=⟨by rw [show μ x univ=ENNReal.ofReal (‖x‖^2) from hMass x];exact ENNReal.ofReal_lt_top⟩
  let ν:=μ u+μ v+μ (u+v)
  letI:IsFiniteMeasure ν:=by dsimp [ν];infer_instance
  letI:ν.Regular:=inferInstance
  obtain ⟨c,hc⟩:=actualSharedLpApprox ν f hf
  have hu:μ u≤ν:=(Measure.le_add_right (le_refl _)).trans (Measure.le_add_right (le_refl _))
  have hv:μ v≤ν:=(Measure.le_add_left (le_refl _)).trans (Measure.le_add_right (le_refl _))
  have huv:μ (u+v)≤ν:=Measure.le_add_left (le_refl _)
  let m:=fun x:K=>actualSelectedBoundedMemLp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass x f hf
  have tu:=actualSelectedBorelVector_approx S B R hMem hA hAR hC hCR hM hMR hS hSR hMass u f hf c (hc (μ u) hu (m u))
  have tv:=actualSelectedBorelVector_approx S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf c (hc (μ v) hv (m v))
  have tuv:=actualSelectedBorelVector_approx S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (u+v) f hf c (hc (μ (u+v)) huv (m (u+v)))
  simp_rw [map_add] at tuv
  exact tendsto_nhds_unique tuv (tu.add tv)

include hMR hSR in
theorem actualSelectedBorelVector_smul (z:ℂ) (v:K) (f:FourMomentum→ℂ) (hf:BoundedSymbol f):
    actualSelectedBorelVector S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (z•v) f hf=
    z•actualSelectedBorelVector S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf:=by
  let μ:=fun v:K=>actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  letI reg (x:K):(μ x).Regular:=by
    dsimp [μ,actualSelectedCompactMeasure,RealRMK.rieszMeasure]
    infer_instance
  letI fin (x:K):IsFiniteMeasure (μ x):=⟨by rw [show μ x univ=ENNReal.ofReal (‖x‖^2) from hMass x];exact ENNReal.ofReal_lt_top⟩
  let ν:=μ v+μ (z•v)
  letI:IsFiniteMeasure ν:=by dsimp [ν];infer_instance
  letI:ν.Regular:=inferInstance
  obtain ⟨c,hc⟩:=actualSharedLpApprox ν f hf
  have hv:μ v≤ν:=Measure.le_add_right (le_refl _)
  have hzv:μ (z•v)≤ν:=Measure.le_add_left (le_refl _)
  let m:=fun x:K=>actualSelectedBoundedMemLp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass x f hf
  have tv:=actualSelectedBorelVector_approx S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf c (hc (μ v) hv (m v))
  have tzv:=actualSelectedBorelVector_approx S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (z•v) f hf c (hc (μ (z•v)) hzv (m (z•v)))
  simp_rw [map_smul] at tzv
  exact tendsto_nhds_unique tzv (tendsto_const_nhds.smul tv)

#print axioms XuGap.actualSelectedBorelVector_approx
#print axioms XuGap.actualSelectedBorelVector_add
#print axioms XuGap.actualSelectedBorelVector_smul
end XuGap
