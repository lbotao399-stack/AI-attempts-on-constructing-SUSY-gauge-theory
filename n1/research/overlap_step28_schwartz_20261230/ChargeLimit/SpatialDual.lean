import ChargeLimit.SpatialRow
import ChargeLimit.BoostCone

/-! For rotations fixing the time axis, the transpose action on
momentum is the inverse spatial rotation in every slot. -/
noncomputable section
open Paper MeasureTheory Filter SchwartzKernel FourierTransform
open scoped FourierTransform InnerProductSpace SchwartzMap
namespace ChargeLimit.Rotation
open Physical Physical.Frames Ordered Tubes
variable {k : ℕ} {A : Spin}

def onBundle (k : ℕ) (A : Spin) : Bundle k ≃L[ℝ] Bundle k :=
  ((ee X k).trans (onPoints k A)).trans (ee X k).symm

lemma onBundle_apply (A : Spin) (x : Bundle k) (i : Fin k) :
    onBundle k A x i = L A (x i) := rfl

lemma bundle_inverse (A : Spin) (x : Bundle k) : onBundle k A⁻¹ (onBundle k A x) = x := by
  apply PiLp.ext
  intro i
  exact inverse A (x i)

lemma bundle_integral (A : Spin) (f : Bundle k → ℂ) :
    (∫ x, f (onBundle k A x)) = ∫ x, f x := by
  let g := f ∘ (ee X k).symm
  exact (volume_formula (g ∘ onPoints k A)).trans
    (((points_preserving k A).integral_comp (onPoints k A).toHomeomorph.measurableEmbedding g).trans
      (volume_formula g).symm)

lemma SpatialSpin.transpose (h : SpatialSpin A) (μ ν : Fin 4) :
    lorentz A⁻¹ ν μ = lorentz A μ ν := by
  rw [← signs]
  by_cases hm : μ=3
  · by_cases hn : ν=3 <;> simp [metric,hm,hn,h.row]
  by_cases hn : ν=3
  · simp [hn,h.col,hm]
  simp [metric,hn,hm]

lemma SpatialSpin.dual (h : SpatialSpin A) (x y : X) :
    ⟪L A x,y⟫_ℝ = ⟪x,L A⁻¹ y⟫_ℝ := by
  simp only [PiLp.inner_apply,Real.inner_apply,L_apply,Matrix.mulVec,dotProduct,
    h.transpose,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma SpatialSpin.bundle_dual (h : SpatialSpin A) (x y : Bundle k) :
    ⟪onBundle k A x,y⟫_ℝ = ⟪x,onBundle k A⁻¹ y⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => h.dual _ _

def dual (k : ℕ) (A : Spin) : 𝓢(Bundle k,ℂ) →L[ℂ] 𝓢(Bundle k,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (onBundle k A⁻¹)

lemma dual_apply (A : Spin) (f : 𝓢(Bundle k,ℂ)) (x : Bundle k) :
    dual k A f x = f (onBundle k A⁻¹ x) := rfl

lemma SpatialSpin.fourier (h : SpatialSpin A) (f : 𝓢(Bundle k,ℂ)) :
    Rotation.dual k A (𝓕 f) = 𝓕 (Rotation.dual k A f) := by
  ext1 x
  rw [dual_apply,SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,
    Real.fourier_eq',Real.fourier_eq']
  conv_rhs => rw [← bundle_integral A]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [h.bundle_dual,dual_apply,bundle_inverse]

lemma SpatialSpin.dual_packet (h : SpatialSpin A) (f : Fin k → Test) :
    Rotation.dual k A (𝓕⁻ (productTest f)) = 𝓕⁻ (productTest (acted A f)) := by
  apply (Function.LeftInverse.injective (show Function.LeftInverse (fun f : 𝓢(Bundle k,ℂ) => 𝓕⁻ f)
    (fun f => 𝓕 f) from fourierInv_fourier_eq))
  dsimp only
  rw [← h.fourier,fourier_fourierInv_eq,fourier_fourierInv_eq]
  ext1 ξ
  simp only [dual_apply,product_apply,onBundle_apply,acted_apply]

end ChargeLimit.Rotation
