import ChargeLimit.HeatIdentification

/-! Uniqueness on every tube line. A heat-bounded analytic function
is precisely the continuation of its reconstructed boundary, and
the boundary is the unique restricted transform with that property. -/
noncomputable section
open Paper Complex Filter MeasureTheory Set FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ} {z : ComplexPoints k}
  {F : Functional k} {φ : 𝓢(Bundle k,ℂ)}

lemma line_analytic (h : DifferentiableOn ℂ H (tube k)) {v : ComplexPoints k} {t : ℂ}
    (hz : z ∈ tube k) (ht : track z v t ∈ tube k) :
    AnalyticOnNhd ℂ (H ∘ track z v) (segment ℝ 0 t) := by
  have hd := track_diff z v
  have ho := (tube_open k).preimage hd.continuous
  exact ((h.comp hd.differentiableOn (mapsTo_preimage _ _)).analyticOnNhd ho).mono
    (track_inside hz ht)

lemma decompose (z : ComplexPoints k) :
    ∃ x y : Bundle k, track (vertical k 1 + realAxis x) (realAxis y) I = z := by
  let w := z - vertical k 1
  let x : Bundle k := WithLp.toLp 2 fun i => WithLp.toLp 2 fun μ => (w i μ).re
  have he : realAxis x + I • realAxis (imaginary w) = w := by
    funext i μ
    rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,mul_comm I]
    exact re_add_im (w i μ)
  exact ⟨x,imaginary w,by rw [track,add_assoc,he]; exact add_sub_cancel _ _⟩

theorem Boundary.identifies (hf : Boundary H F) (h : Bound H N C) :
    EqOn (continuation F) H (tube k) := by
  intro z hz
  obtain ⟨x,y,he⟩ := decompose z
  rw [← he] at hz ⊢
  have ha := add_real (vertical_tube k one_pos) x
  refine identify (line_analytic (hf.restricted h).holomorphic ha hz)
    (line_analytic h.analytic ha hz) ?_
  intro r
  simp only [Function.comp_apply,track,← real_scale,add_assoc,← real_add]
  exact hf.on_slice h _

lemma unique_continuation {G : Functional k} (hf : Restricted F) (hg : Restricted G)
    (he : EqOn (continuation F) (continuation G) (tube k)) : F = G := by
  ext1 φ
  have ht := (hf.edge (𝓕 φ)).2
  have hu := (hg.edge (𝓕 φ)).2
  rw [fourierInv_fourier_eq] at ht hu
  refine tendsto_nhds_unique (ht.congr' ?_) hu
  filter_upwards [self_mem_nhdsWithin] with t htp
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [he (shifted_inside htp x.ofLp)]

theorem Bound.reconstruction (h : Bound H N C) :
    ∃! F : Functional k, Restricted F ∧ EqOn (continuation F) H (tube k) := by
  obtain ⟨F,hf⟩ := h.exists_boundary
  exact ⟨F,⟨hf.restricted h,hf.identifies h⟩,fun _ hg => unique_continuation hg.1
    (hf.restricted h) (hg.2.trans (hf.identifies h).symm)⟩

end ChargeLimit.Heat
