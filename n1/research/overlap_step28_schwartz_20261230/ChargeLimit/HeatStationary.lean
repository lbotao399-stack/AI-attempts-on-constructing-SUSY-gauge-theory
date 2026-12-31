import ChargeLimit.HeatBoundary

/-! The direction corresponding to a translation of all insertions
is an entire complex line in the domain of the bound. Liouville's
theorem forces invariance, including for the empty word. -/
noncomputable section
open Paper Complex Filter MeasureTheory Set FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ} {z : ComplexPoints k}
  {F : Functional k} {φ : 𝓢(Bundle k,ℂ)}

lemma common_forward (k : ℕ) (a : X) (s : ℂ) :
    forward (s • realAxis (diagonal k 0 a)) := by
  intro i j _
  have he : imaginary (s • realAxis (diagonal k 0 a)) j =
      imaginary (s • realAxis (diagonal k 0 a)) i := by
    ext μ
    simp [imaginary,realAxis,diagonal_apply]
  simp [he,weakFuture,lorentzForm]

theorem Bound.stationary (h : Bound H N C) (hz : z ∈ tube k) (a : X) :
    H (z + realAxis (diagonal k 0 a)) = H z := by
  let Z := track z (realAxis (diagonal k 0 a))
  have hd : Differentiable ℂ (H ∘ Z) := by
    intro s
    exact (h.analytic.differentiableAt ((tube_open k).mem_nhds
      (add_forward hz (common_forward k a s)))).comp s (track_diff _ _ s)
  obtain ⟨B,hB⟩ := h.local_bound hz
  have hb : Bornology.IsBounded (range (H ∘ Z)) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨B,?_⟩
    rintro _ ⟨s,rfl⟩
    exact hB.self_of_nhds _ (common_forward k a s)
  simpa [Z,track] using hd.apply_eq_apply_of_bounded hb 1 0

lemma modulate_compact (hφ : HasCompactSupport (⇑φ)) (x : Bundle k) :
    HasCompactSupport (⇑(modulate φ x)) := by
  rw [show ⇑(modulate φ x) = ⇑φ * SchwartzKernel.wave x from
    funext fun ξ => modulate_apply φ x ξ]
  exact hφ.mul_right

theorem Boundary.stationary (hf : Boundary H F) (h : Bound H N C)
    (hφ : HasCompactSupport (⇑φ)) (a : X) :
    F (modulate φ (diagonal k 0 a)) = F φ := by
  let x := diagonal k 0 a
  have he (w : ComplexPoints k) :
      phase (modulate_compact hφ x) w = modulate (phase hφ w) x := by
    ext ξ
    rw [phase_apply,modulate_apply,modulate_apply,phase_apply,mul_right_comm]
  rw [hf _ (modulate_compact hφ x),hf _ hφ,initial,initial,he,← slice_real]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [add_right_comm,h.stationary (add_real (vertical_tube k one_pos) y) a]

theorem Boundary.total (hf : Boundary H F) (h : Bound H N C)
    (g : Test) (hg : g 0 = 0) (φ : 𝓢(Bundle k,ℂ)) :
    F (multiplier (tailSum k 0) g φ) = 0 := by
  refine compact_induction (P:=fun ψ => F (multiplier (tailSum k 0) g ψ) = 0)
    (isClosed_eq (F.continuous.comp (multiplier _ _).continuous) continuous_const) ?_ φ
  intro ψ hc
  have he := (integrate_waves F ψ (𝓕 g) (tailSum k 0) (diagonal k 0) (dual_pair 0)).2
  rw [fourierInv_fourier_eq] at he
  simp_rw [hf.stationary h hc] at he
  have hi : 𝓕⁻ (⇑(𝓕 g : Test)) (0:X) = 0 := by
    rw [← SchwartzMap.fourierInv_coe,fourierInv_fourier_eq,hg]
  rw [Real.fourierInv_eq'] at hi
  simp only [inner_zero_right,mul_zero,ofReal_zero,zero_mul,exp_zero,one_smul] at hi
  rw [← he,integral_mul_const,hi,zero_mul]

end ChargeLimit.Heat
