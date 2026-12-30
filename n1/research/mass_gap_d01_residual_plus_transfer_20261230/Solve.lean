import MassLift.Probes

/-! Solve the finite matching equations with one bound on the coefficients. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {ι J D : Type*} {l : Filter ι} {d : ℕ}
variable [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
/-- Either a direction has zero norm, or some fixed test separates
its normalized direction. The bound also rules out a moving kernel. -/
theorem control {B : ℝ} {A : J → Fin d → ℂ} {b : J → ℂ}
    (h : ∀ x : Fin d → ℂ, ‖x‖ = 1 → ∃ j, ‖b j‖ < B * ‖readout (A j) x‖)
    {x : Fin d → ℂ} (hx : x ≠ 0) :
    ∃ j, ‖x‖ * ‖b j‖ < B * ‖readout (A j) x‖ := by
  have h0 := norm_pos_iff.mpr hx
  have norm : ‖((‖x‖ : ℂ)⁻¹) • x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0,
      inv_mul_cancel₀ h0.ne']
  obtain ⟨j, hj⟩ := h _ norm
  rw [readout_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0,
    ← mul_assoc, mul_comm B, mul_assoc, inv_mul_eq_div] at hj
  exact ⟨j, by rw [mul_comm]; exact (lt_div_iff₀ h0).mp hj⟩

theorem bounded_choice {A : ι → J → Fin d → ℂ} {L : J → Fin d → ℂ}
    (h : ∀ j k, Tendsto (fun i => A i j k) l (𝓝 (L j k)))
    (sep : ∀ x, (∀ j, readout (L j) x = 0) → x = 0)
    {b : ι → J → ℂ} (hb : ∀ j, ∃ M, ∀ᶠ i in l, ‖b i j‖ ≤ M)
    (e : (Fin d → ℂ) ≃ₗ[ℂ] D) (T : ι → D →ₗ[ℂ] D) (w : ι → D)
    (ker : ∀ i x, T i (e x) = 0 → ∀ j, readout (A i j) x = 0)
    (match_target : ∀ i x, T i (e x) = w i → ∀ j, readout (A i j) x = b i j) :
    ∃ (x : ι → Fin d → ℂ) (B : ℝ), 0 < B ∧
      ∀ᶠ i in l, Function.Bijective (T i) ∧ T i (e (x i)) = w i ∧ ‖x i‖ ≤ B := by
  classical
  obtain ⟨B, hB, hd⟩ := detection h sep hb
  let x (i : ι) := e.symm (Function.invFun (T i) (w i))
  refine ⟨x, B, hB, ?_⟩
  filter_upwards [hd] with i hi
  have inj : Function.Injective (T i) := by
    apply (injective_iff_map_eq_zero _).2
    intro y hy
    obtain ⟨c, rfl⟩ := e.surjective y
    by_cases hc : c = 0
    · rw [hc, map_zero]
    obtain ⟨j, hj⟩ := control hi hc
    rw [ker i c hy j, norm_zero, mul_zero] at hj
    exact (not_lt_of_ge (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hj).elim
  have sur := LinearMap.surjective_of_injective inj
  have ex : T i (e (x i)) = w i := by
    dsimp only [x]
    rw [e.apply_symm_apply]
    exact Function.rightInverse_invFun sur _
  refine ⟨⟨inj, sur⟩, ex, ?_⟩
  by_cases hx : x i = 0
  · rw [hx, norm_zero]
    exact hB.le
  obtain ⟨j, hj⟩ := control hi hx
  rw [match_target i _ ex j] at hj
  exact (lt_of_mul_lt_mul_right hj (norm_nonneg _)).le

#print axioms MassLift.control
#print axioms MassLift.bounded_choice

end MassLift
end
