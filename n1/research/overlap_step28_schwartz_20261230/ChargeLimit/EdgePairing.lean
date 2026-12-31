import ChargeLimit.TubeFunction
import ChargeLimit.EdgeGrowth

/-! Integrability and the boundary limit on the Euclidean product
space carrying its inner-product volume. The measure comparison with
the article's product of one-point volumes is made separately. -/
noncomputable section
open Paper Filter MeasureTheory SchwartzKernel FourierTransform
open scoped Topology InnerProductSpace SchwartzMap FourierTransform
namespace ChargeLimit.Tubes
open Ordered
variable {k : ℕ} {F : Functional k} {g : Bundle k → ℂ} {c B t : ℝ}

def edgeLine (k : ℕ) := exponent k (vertical k 1)

lemma edgeLine_smul (k : ℕ) (t : ℝ) :
    exponent k (vertical k t) = t • edgeLine k := by
  rw [vertical_smul,map_smul]
  ext1 x
  rw [smul_apply,smul_apply,Complex.real_smul]
  rfl

lemma translated_fit (hg : Function.HasTemperateGrowth g)
    (h1 : ∀ ξ ∈ jointCone k, ∀ᶠ x in 𝓝 ξ, g x = 1)
    (hd : Damped g (edgeLine k) B c) (hc : 0 < c) (ht : 0 < t) (x : Bundle k) :
    FitsPhase (shifted t x.ofLp) (modulate
      (dampedTest hg (t • edgeLine k) (hd.smul ht.le) (mul_pos ht hc)) x) := by
  intro ξ hξ
  filter_upwards [h1 ξ hξ] with a ha
  rw [modulate_apply,exponent_shift,Complex.exp_add,edgeLine_smul]
  change g a * Complex.exp _ * wave x a = _
  rw [ha,one_mul]
  rfl

theorem Restricted.edge_integral (h : Restricted F) (hg : Function.HasTemperateGrowth g)
    (h1 : ∀ ξ ∈ jointCone k, ∀ᶠ x in 𝓝 ξ, g x = 1)
    (hd : Damped g (edgeLine k) B c) (hc : 0 < c) (ht : 0 < t) (P : 𝓢(Bundle k,ℂ)) :
    Integrable (fun x : Bundle k => P x * continuation F (shifted t x.ofLp)) ∧
    (∫ x : Bundle k, P x * continuation F (shifted t x.ofLp)) =
      F (edgeTest g (edgeLine k) (𝓕⁻ P) t) := by
  let ψ := dampedTest hg (t • edgeLine k) (hd.smul ht.le) (mul_pos ht hc)
  have he (x : Bundle k) :
      continuation F (shifted t x.ofLp) = F (modulate ψ x) :=
    h.value (shifted_inside ht _) (translated_fit hg h1 hd hc ht x)
  let J := ContinuousLinearMap.id ℝ (Bundle k)
  have hw := integrate_waves F ψ P J J (fun a b => real_inner_comm _ _)
  have hm : multiplier J (𝓕⁻ P) ψ = edgeTest g (edgeLine k) (𝓕⁻ P) t := by
    ext ξ
    rw [mult_apply,edge_apply hg hd hc.le ht.le,mul_comm]
    rfl
  rw [hm] at hw
  simp_rw [he]
  exact hw

theorem Restricted.edge (h : Restricted F) (P : 𝓢(Bundle k,ℂ)) :
    (∀ t > 0, Integrable (fun x : Bundle k => P x * continuation F (shifted t x.ofLp))) ∧
    Tendsto (fun t => ∫ x : Bundle k, P x * continuation F (shifted t x.ofLp))
      (𝓝[>] 0) (𝓝 (F (𝓕⁻ P))) := by
  let z := vertical k 1
  obtain ⟨δ,hδ,hm⟩ := cone_margin (vertical_tube k one_pos)
  let g := cutoff (imaginary z) δ
  have hg : Function.HasTemperateGrowth g := cutoff_growth (imaginary z) δ
  have h1 := hm.near_one hδ
  have hd : Damped g (edgeLine k) (2 * Real.pi * (2+δ)) (Real.pi*δ) :=
    zone_damped hδ (center_mem z hδ)
  have hc := mul_pos Real.pi_pos hδ
  have hi (t) (ht : 0 < t) := h.edge_integral hg h1 hd hc ht P
  refine ⟨fun t ht => (hi t ht).1,?_⟩
  have eq : F (edgeTest g (edgeLine k) (𝓕⁻ P) 0) = F (𝓕⁻ P) := by
    refine h.congr fun ξ hξ => ?_
    filter_upwards [h1 ξ hξ] with x hx
    change g x = 1 at hx
    rw [edge_apply hg hd hc.le le_rfl,edgeFactor,hx,smul_apply,zero_smul,
      Complex.exp_zero,one_mul,one_mul]
  have hl := (F.continuous.tendsto _).comp (edge_limit hg hd hc.le (𝓕⁻ P))
  rw [← eq]
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hi t ht).2.symm

end ChargeLimit.Tubes
