import ChargeLimit.HeatCap
import ChargeLimit.HeatReadout

/-! The boundary limit holds as the whole displacement tends to
zero through the tube. In particular adjacent gaps need not approach
the boundary at comparable speeds. -/
noncomputable section
open Paper Complex Filter MeasureTheory Set FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ} {z : ComplexPoints k}
  {F : Functional k} {φ : 𝓢(Bundle k,ℂ)}

lemma phase_real (hφ : HasCompactSupport (⇑φ)) (x : Bundle k) :
    phase hφ (realAxis x) = modulate φ x := by
  ext ξ
  rw [phase_apply,real_exponent,modulate_apply]
  rfl

lemma Bound.compact_transport (h : Bound H N C) (hz : z ∈ tube k)
    (hφ : HasCompactSupport (⇑φ)) :
    slice H z φ = initial H (phase_compact hφ z) := by
  obtain ⟨x,y,he⟩ := decompose z
  unfold track at he
  have ht := h.transport (add_real (vertical_tube k one_pos) x) y
    (show vertical k 1 + realAxis x + I • realAxis y ∈ tube k by rwa [he]) hφ
  rw [he,slice_real,← phase_real (phase_compact hφ _),phase_add] at ht
  rw [ht,initial,phase_add]
  congr 2
  rw [← he]
  abel

lemma cap_near (hz : z ∈ tube k) {ξ : Bundle k} (hξ : ξ ∈ jointCone k) :
    ∀ᶠ x in 𝓝 ξ, capped (exponent k z x) = exp (exponent k z x) := by
  obtain ⟨δ,hδ,hm⟩ := cone_margin hz
  have he : (exponent k z ξ).re < 1 := by
    rw [exponent_real]
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by have := Real.pi_pos; linarith)
      ((mul_nonneg hδ.le (norm_nonneg _)).trans (hm _ hξ))) one_pos
  exact (((Complex.continuous_re.comp (exponent k z).continuous).tendsto ξ).eventually
    (gt_mem_nhds he)).mono fun _ h => cap_agrees h.le

theorem Boundary.any_slice (hf : Boundary H F) (h : Bound H N C) (hz : z ∈ tube k)
    (φ : 𝓢(Bundle k,ℂ)) : slice H z φ = F (damp z φ) := by
  refine compact_induction (P:=fun ψ => slice H z ψ = F (damp z ψ))
    (isClosed_eq (h.frequency hz).continuous (F.continuous.comp (damp z).continuous)) ?_ φ
  intro ψ hc
  rw [h.compact_transport hz hc,← hf _ (phase_compact hc _)]
  refine (hf.restricted h).congr fun ξ hξ => ?_
  filter_upwards [cap_near hz hξ] with x hx
  rw [damp_apply,phase_apply,hx,mul_comm]

theorem Boundary.any_edge (hf : Boundary H F) (h : Bound H N C) (φ : 𝓢(Bundle k,ℂ)) :
    Tendsto (fun z => slice H z φ) (𝓝[tube k] 0) (𝓝 (F φ)) := by
  have ht := (F.continuous.comp (continuous_damp φ)).continuousWithinAt (x:=0) (s:=tube k)
  rw [ContinuousWithinAt,Function.comp_apply,damp_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (hf.any_slice h hz φ).symm

open Reconstruction

theorem Bound.product_edge (h : Bound H N C) {D : Data} {l : Fin k → Paper.Field}
    (hr : ∀ (f : 𝓢(Points k,ℂ)), TimeOrdered f → D.get l f = project l H f)
    (f : Fin k → Test) :
    Tendsto (fun z => ∫ x : Points k, packet f x * H (z + realAxis (WithLp.toLp 2 x)))
      (𝓝[tube k] 0) (𝓝 (D.moment (tuple l f))) := by
  obtain ⟨F,hf⟩ := h.exists_boundary
  rw [(hf.realizes h hr).moment f]
  refine (hf.any_edge h (𝓕⁻ (productTest f))).congr fun z => ?_
  rw [slice,fourier_fourierInv_eq,smear,← volume_formula]
  rfl

end ChargeLimit.Heat
