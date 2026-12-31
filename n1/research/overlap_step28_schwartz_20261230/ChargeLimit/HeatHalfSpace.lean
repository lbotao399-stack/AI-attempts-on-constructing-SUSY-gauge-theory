import ChargeLimit.PhaseDecay
import ChargeLimit.HeatSeparation

/-! Move an interior slice to infinity in an imaginary direction
that separates the compact frequency support. In the transported
pairing the kernel stays bounded and the compensated test goes to
zero in Schwartz topology. -/
noncomputable section
open Paper Complex Filter MeasureTheory Set FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ} {z : ComplexPoints k}
  {F : Functional k} {φ : 𝓢(Bundle k,ℂ)}

lemma forward.plus_real {w : ComplexPoints k} (h : forward w) (x : Bundle k) :
    forward (w + realAxis x) := by
  have he : imaginary (w + realAxis x) = imaginary w := by
    ext i μ
    simp [imaginary,realAxis]
  intro i j hij
  rw [he]
  exact h i j hij

lemma Bound.transport_back (h : Bound H N C) (hz : z ∈ tube k) (a : Bundle k)
    {s : ℝ} (hw : forward ((s:ℂ) • I • realAxis a)) (hφ : HasCompactSupport (⇑φ)) :
    slice H z φ = slice H (z + (s:ℂ) • I • realAxis a)
      (phase hφ (-((s:ℂ) • I • realAxis a))) := by
  rw [← mul_smul] at hw ⊢
  rw [h.transport hz a (add_forward hz hw) (phase_compact hφ _),phase_add,
    neg_add_cancel,phase_zero]

theorem Bound.negative (h : Bound H N C) (hz : z ∈ tube k) (a : Bundle k)
    (ha : ∀ s : ℝ, 0 ≤ s → forward ((s:ℂ) • I • realAxis a))
    (hφ : HasCompactSupport (⇑φ)) (hn : ∀ ξ ∈ tsupport φ, ⟪a,ξ⟫_ℝ < 0) :
    slice H z φ = 0 := by
  obtain ⟨B,hB⟩ := h.local_bound hz
  have ht := phase_decay hφ (fun ξ hx => negative_exponent ξ a (hn ξ hx))
  let L := (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (Bundle k))).comp
    (fourierCLM ℂ 𝓢(Bundle k,ℂ))
  have hu := ((L.continuous.tendsto 0).comp ht).norm.const_mul B
  rw [map_zero,norm_zero,mul_zero] at hu
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hu
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [h.transport_back hz a (ha s hs) hφ]
  apply h.norm_smear (add_forward hz (ha s hs))
  intro x
  rw [add_assoc]
  exact hB.self_of_nhds _ ((ha s hs).plus_real x)

theorem Boundary.halfSpace (hf : Boundary H F) (h : Bound H N C) (n : ℕ) {v : X}
    (hv : weakFuture v) (hφ : HasCompactSupport (⇑φ))
    (hn : ∀ ξ ∈ tsupport φ, ⟪v,tailSum k n ξ⟫_ℝ < 0) : F φ = 0 := by
  rw [hf _ hφ,initial]
  refine h.negative (vertical_tube k one_pos) (diagonal k n v)
    (fun _ hs => suffix_forward k n hv hs) (phase_compact hφ _) ?_
  intro ξ hx
  rw [real_inner_comm,dual_pair]
  exact hn ξ (phase_support hφ _ hx)

end ChargeLimit.Heat
