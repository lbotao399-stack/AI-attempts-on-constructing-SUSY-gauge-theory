import ChargeLimit.TiedBoundary

/-! On a partially closed face the multiplier depends on a single
linear form. It can be written as an integral of real translations
having the same displacement at the two tied positions. -/
noncomputable section
open Paper Complex MeasureTheory FourierTransform
open scoped Real SchwartzMap InnerProductSpace FourierTransform
namespace ChargeLimit.Rotation
open Ordered Tubes
variable {k : ℕ}

def rate : ℝ →L[ℝ] ℂ := (-(2*π) : ℝ) • ofRealCLM

lemma rate_apply (x : ℝ) : rate x = ((-(2*π)*x:ℝ):ℂ) := by
  simp [rate,smul_apply,Complex.real_smul]

lemma rate_damped : Damped (cutoff (1:ℝ) 0) rate (2*π*4) (2*π) := by
  intro x hx
  have h := cutoff_support le_rfl hx
  simp at h
  rw [rate_apply,ofReal_re,Real.norm_eq_abs]
  have ha : |x| ≤ 4+x := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith [Real.pi_pos]

def lineTest : 𝓢(ℝ,ℂ) := dampedTest (cutoff_growth _ _) rate rate_damped (by positivity)

def layerCoord (j : Fin k) := innerSL ℝ (imaginary (layer j))
def spanMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight x

lemma spanMap_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (u : ℝ) :
    spanMap x u = u • x := rfl

def displacement (j : Fin k) : ℝ →L[ℝ] Bundle k :=
  spanMap (E:=Bundle k) (imaginary (layer j))

lemma displacement_apply (j : Fin k) (u : ℝ) (a : Fin k) :
    displacement j u a = Tubes.tick (-(u * date j a)) := by
  rw [displacement,spanMap_apply,PiLp.smul_apply]
  ext μ
  by_cases h : μ=3 <;> simp [Tubes.tick,imaginary,layer,h]

lemma displacement_dual (j : Fin k) (x : Bundle k) (u : ℝ) :
    ⟪x,displacement j u⟫_ℝ = ⟪u,layerCoord j x⟫_ℝ := by
  rw [displacement,spanMap_apply]
  change ⟪x,u • imaginary (layer j)⟫_ℝ = ⟪u,⟪imaginary (layer j),x⟫_ℝ⟫_ℝ
  rw [real_inner_smul_right,real_inner_comm,Real.inner_apply,mul_comm]

lemma layer_rate (j : Fin k) (ξ : Bundle k) :
    exponent k (layer j) ξ = rate (layerCoord j ξ) := by
  apply Complex.ext
  · rw [exponent_real,rate_apply,ofReal_re]
    rfl
  rw [rate_apply,ofReal_im,exponent_apply]
  simp [mul_im,mul_re,Complex.re_sum,layer]

lemma layer_test (j : Fin k) (φ : 𝓢(Bundle k,ℂ)) :
    multiplier (layerCoord j) lineTest φ =
      edgeTest (cutoff (imaginary (layer j)) 0) (exponent k (layer j)) φ 1 := by
  ext1 ξ
  rw [mult_apply,edge_apply (cutoff_growth _ _) (weak_damping _) le_rfl zero_le_one,
    edgeFactor,one_smul,layer_rate]
  change cutoff (1:ℝ) 0 (layerCoord j ξ) * _ * φ ξ = _
  have he : cutoff (1:ℝ) 0 (layerCoord j ξ) = cutoff (imaginary (layer j)) 0 ξ := by
    simp [cutoff,ramp,layerCoord]
  rw [he]

theorem slide_integral (F : Functional k) (j : Fin k) (φ : 𝓢(Bundle k,ℂ)) :
    slide F (layer j) 1 φ =
      ∫ u : ℝ, 𝓕 lineTest u * F (modulate φ (displacement j u)) := by
  have he := (integrate_waves F φ (𝓕 lineTest) (layerCoord j) (displacement j)
    (displacement_dual j)).2
  rw [fourierInv_fourier_eq,layer_test] at he
  exact he.symm

end ChargeLimit.Rotation
