import ChargeLimit.ComplexBoost
import ChargeLimit.ProductVolume
import ChargeLimit.LorentzVolume
import ChargeLimit.WaveIntegral

/-! Simultaneous real boosts on all slots preserve volume. With the
article sign convention a real boost is symmetric for the Euclidean
pairing in the Fourier transform. -/
noncomputable section
open Paper MeasureTheory SchwartzKernel FourierTransform Filter
open scoped FourierTransform InnerProductSpace SchwartzMap
namespace ChargeLimit.Wedge
open Physical Frames Ordered Tubes
variable {k : ℕ}

def action (k : ℕ) (t : ℝ) : Points k ≃L[ℝ] Points k :=
  ContinuousLinearEquiv.piCongrRight (fun _ => L (boost t))

def bundle (k : ℕ) (t : ℝ) : Bundle k ≃L[ℝ] Bundle k :=
  ((ee X k).trans (action k t)).trans (ee X k).symm

lemma bundle_apply (t : ℝ) (x : Bundle k) (j : Fin k) :
    bundle k t x j = L (boost t) (x j) := rfl

lemma undo (t : ℝ) (x : Bundle k) : bundle k (-t) (bundle k t x) = x := by
  apply PiLp.ext
  intro i
  rw [bundle_apply,bundle_apply,boost_neg,inverse]

lemma change_variables (t : ℝ) (f : Bundle k → ℂ) :
    (∫ x, f (bundle k t x)) = ∫ x, f x := by
  have hp : MeasurePreserving (action k t) volume volume :=
    volume_preserving_pi (f:=fun _ : Fin k => ⇑(L (boost t))) (fun _ => lorentz_volume _)
  let g := f ∘ (ee X k).symm
  exact (volume_formula (g ∘ action k t)).trans
    ((hp.integral_comp (action k t).toHomeomorph.measurableEmbedding g).trans
      (volume_formula g).symm)

lemma symmetric_real (t : ℝ) (x y : X) : ⟪L (boost t) x,y⟫_ℝ = ⟪x,L (boost t) y⟫_ℝ := by
  rw [boost_action,boost_action]
  simp [PiLp.inner_apply,Fin.sum_univ_four,realAction]
  ring

lemma symmetric (t : ℝ) (x y : Bundle k) :
    ⟪bundle k t x,y⟫_ℝ = ⟪x,bundle k t y⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => symmetric_real t _ _

def precompose (k : ℕ) (t : ℝ) : 𝓢(Bundle k,ℂ) →L[ℂ] 𝓢(Bundle k,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (bundle k t)

lemma precompose_apply (t : ℝ) (f : 𝓢(Bundle k,ℂ)) (x : Bundle k) :
    precompose k t f x = f (bundle k t x) := rfl

lemma fourier_precompose (t : ℝ) (f : 𝓢(Bundle k,ℂ)) :
    precompose k (-t) (𝓕 f) = 𝓕 (precompose k t f) := by
  ext1 x
  rw [precompose_apply,SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,
    Real.fourier_eq',Real.fourier_eq',← change_variables t]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [symmetric,show bundle k t (bundle k (-t) x) = x by simpa using undo (-t) x,
    precompose_apply]

end ChargeLimit.Wedge
