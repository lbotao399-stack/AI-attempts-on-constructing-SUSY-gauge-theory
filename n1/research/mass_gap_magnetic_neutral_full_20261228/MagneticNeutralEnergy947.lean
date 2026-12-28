import XuGap.MagneticPhysicalEnergy947
namespace XuGap.MagneticNeutralEnergy947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947 XuGap.MagneticMixedDerivatives947
open XuGap.MagneticPhysicalSeam947 XuGap.MagneticDiracAnticommutator947
open XuGap.MagneticCoverDescent947 XuGap.MagneticCoverCov947 XuGap.MagneticDiracGreen947
open XuGap.MagneticDiracIntegralEnergy947 XuGap.MagneticMeasureBounds947 XuGap.MagneticLandauNormIdentity947
open XuGap.MagneticPhysicalEnergy947

def neutralGammaD (i:Fin 4) (f:MagCoord→Spin) (x:MagCoord) : Spin := gamma i (pD i f x)

theorem neutral_cov (i:Fin 4) (f:MagCoord→Spin) : cov (magneticC 0 0) i f=pD i f := by
  funext x
  fin_cases i <;> simp [cov,magneticC]

theorem neutral_D (i j:Fin 4) (f:MagCoord→Spin) (x:MagCoord) :
    D 0 0 i j f x=neutralGammaD i f x+neutralGammaD j f x := by
  unfold D neutralGammaD
  rw [neutral_cov,neutral_cov]

theorem neutralGammaD_C1 (i:Fin 4) (f:MagCoord→Spin) (hf:ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (neutralGammaD i f) := by
  change ContDiff ℝ 1 (((gammaCLM i).restrictScalars ℝ) ∘ pD i f)
  exact ((gammaCLM i).restrictScalars ℝ).contDiff.comp (partial_contDiff i f hf)

theorem neutralGammaD_periodic (i k:Fin 4) (f:MagCoord→Spin) (hf:Differentiable ℝ f)
    (hs:∀ x,f (x+e k)=f x) : ∀ x,neutralGammaD i f (x+e k)=neutralGammaD i f x := by
  intro x
  unfold neutralGammaD
  rw [partial_periodic_y i k f hf hs]

theorem neutralGammaD_anticommute (i j:Fin 4) (hij:i≠j) (f:MagCoord→Spin)
    (hf:ContDiff ℝ 2 f) (x:MagCoord) :
    neutralGammaD i (neutralGammaD j f) x+neutralGammaD j (neutralGammaD i f) x=0 := by
  have h1 := cov_gamma 0 0 i j (pD j f) x ((partial_contDiff j f hf).differentiable (by norm_num) x)
  have h2 := cov_gamma 0 0 j i (pD i f) x ((partial_contDiff i f hf).differentiable (by norm_num) x)
  rw [neutral_cov,neutral_cov] at h1 h2
  unfold neutralGammaD
  rw [h1,h2,partial_commute i j f hf x]
  simpa [hij] using spin_clifford i j (pD j (pD i f) x)

/-- Neutral single gamma derivative cross terms cancel by the actual
periodic Green pairing. This is not a pointwise orthogonality claim. -/
theorem neutral_pair_energy (i j:Fin 4) (hij:i≠j) (u:MagCoord→Spin)
    (hu:ContDiff ℝ 2 u) (hs:∀ k x,u (x+e k)=u x) :
    (∫ z,‖descend (neutralGammaD i u) z+descend (neutralGammaD j u) z‖^2 ∂(magMeasure.prod magMeasure)) =
      (∫ z,‖descend (pD i u) z‖^2 ∂(magMeasure.prod magMeasure))+
      (∫ z,‖descend (pD j u) z‖^2 ∂(magMeasure.prod magMeasure)) := by
  letI := magMeasure_finite
  let u1:=neutralGammaD i u
  let u2:=neutralGammaD j u
  have hud := hu.differentiable (by norm_num)
  have hu' : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have h1 := neutralGammaD_C1 i u hu
  have h2 := neutralGammaD_C1 j u hu
  have h1s k := neutralGammaD_periodic i k u hud (hs k)
  have h2s k := neutralGammaD_periodic j k u hud (hs k)
  have hU := descend_continuous _ hu.continuous (hs 1) (hs 3)
  have hU1 := descend_continuous _ h1.continuous (h1s 1) (h1s 3)
  have hU2 := descend_continuous _ h2.continuous (h2s 1) (h2s 3)
  have hdiff (k:Fin 4) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f) :
      Continuous (neutralGammaD k f) := ((gammaCLM k).continuous.comp
        ((hf.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)))
  have hU12 := descend_continuous _ (hdiff i u2 h2)
    (neutralGammaD_periodic i 1 u2 (h2.differentiable (by norm_num)) (h2s 1))
    (neutralGammaD_periodic i 3 u2 (h2.differentiable (by norm_num)) (h2s 3))
  have hU21 := descend_continuous _ (hdiff j u1 h1)
    (neutralGammaD_periodic j 1 u1 (h1.differentiable (by norm_num)) (h1s 1))
    (neutralGammaD_periodic j 3 u1 (h1.differentiable (by norm_num)) (h1s 3))
  have hz (k:Fin 4) : ∀ x,phase 0 0 k x=1 := by intro x; fin_cases k <;> simp [phase]
  have hG12 := cover_gamma_green 0 0 i u u2 hu' h2 (hs 1) (hs 3) (h2s 1) (h2s 3)
    (fun _ x=>by rw [hz]; simpa using hs 0 x) (fun _ x=>by rw [hz]; simpa using h2s 0 x)
    (fun _ x=>by rw [hz]; simpa using hs 2 x) (fun _ x=>by rw [hz]; simpa using h2s 2 x)
  have hG21 := cover_gamma_green 0 0 j u u1 hu' h1 (hs 1) (hs 3) (h1s 1) (h1s 3)
    (fun _ x=>by rw [hz]; simpa using hs 0 x) (fun _ x=>by rw [hz]; simpa using h1s 0 x)
    (fun _ x=>by rw [hz]; simpa using hs 2 x) (fun _ x=>by rw [hz]; simpa using h1s 2 x)
  simp only [neutral_cov] at hG12 hG21
  have hL12 : Integrable (fun z=>⟪descend (u1) z,descend (u2) z⟫_ℂ) (magMeasure.prod magMeasure) := (continuous_product_memLp 1 _ (hU1.inner hU2)).integrable (by norm_num)
  have hL21 : Integrable (fun z=>⟪descend (u2) z,descend (u1) z⟫_ℂ) (magMeasure.prod magMeasure) := (continuous_product_memLp 1 _ (hU2.inner hU1)).integrable (by norm_num)
  have hM12 : Integrable (fun z=>⟪descend (u) z,descend (neutralGammaD i u2) z⟫_ℂ) (magMeasure.prod magMeasure) := (continuous_product_memLp 1 _ (hU.inner hU12)).integrable (by norm_num)
  have hM21 : Integrable (fun z=>⟪descend (u) z,descend (neutralGammaD j u1) z⟫_ℂ) (magMeasure.prod magMeasure) := (continuous_product_memLp 1 _ (hU.inner hU21)).integrable (by norm_num)
  have hE1 := (continuous_product_memLp 2 _ hU1).integrable_norm_pow (by norm_num)
  have hE2 := (continuous_product_memLp 2 _ hU2).integrable_norm_pow (by norm_num)
  have h := dirac_integrated_cross_energy (magMeasure.prod magMeasure)
    (descend u) (descend u1) (descend u2) (descend (neutralGammaD i u2)) (descend (neutralGammaD j u1))
    hL12 hL21 hM12 hM21 hG12 hG21
    (fun z=>by exact neutralGammaD_anticommute i j hij u hu _) hE1 hE2
  have he (k:Fin 4) (z:HaarRect) : ‖descend (neutralGammaD k u) z‖=‖descend (pD k u) z‖ := by
    change ‖gamma k (descend (pD k u) z)‖=_
    exact gamma_norm k _
  change (∫ z,‖descend (neutralGammaD i u) z+descend (neutralGammaD j u) z‖^2 ∂(magMeasure.prod magMeasure))=_ at h
  simpa only [u1,u2,he] using h

end
end XuGap.MagneticNeutralEnergy947
#print axioms XuGap.MagneticNeutralEnergy947.neutral_cov
#print axioms XuGap.MagneticNeutralEnergy947.neutral_D
#print axioms XuGap.MagneticNeutralEnergy947.neutralGammaD_C1
#print axioms XuGap.MagneticNeutralEnergy947.neutralGammaD_periodic
#print axioms XuGap.MagneticNeutralEnergy947.neutralGammaD_anticommute
#print axioms XuGap.MagneticNeutralEnergy947.neutral_pair_energy
