import Mathlib

/-! # Limits of vectors in a finite-dimensional space

`pair_limit`: linear forms that converge pointwise and vectors that converge have a limit of the pairing. `small_of_separating`: if the limit forms
separate points and the pairings tend to zero, then the vectors tend to zero. No bound on the vectors is assumed. -/

noncomputable section

open scoped Topology
open Filter

namespace Shell

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem pair_limit {F : ℕ → E → ℂ} {G : E → ℂ} (lin : ∀ᶠ j in atTop, IsLinearMap ℂ (F j)) (lG : IsLinearMap ℂ G)
    (conv : ∀ v, Tendsto (fun j => F j v) atTop (𝓝 (G v))) {V : ℕ → E} {W : E}
    (hV : ∀ ℓ : E →ₗ[ℂ] ℂ, Tendsto (fun j => ℓ (V j)) atTop (𝓝 (ℓ W))) : Tendsto (fun j => F j (V j)) atTop (𝓝 (G W)) := by
  let b := Module.finBasis ℂ E
  have ex {A : E → ℂ} (hA : IsLinearMap ℂ A) (v : E) : A v = ∑ m, b.repr v m * A (b m) := by
    conv_lhs => rw [← b.sum_repr v]
    change hA.mk' A _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_smul]; rfl
  rw [ex lG W]
  refine Tendsto.congr' (lin.mono fun j hj => (ex hj (V j)).symm) ?_
  exact tendsto_finset_sum _ fun m _ => (hV (b.coord m)).mul (conv (b m))

theorem small_of_separating {ι : Type*} {F : ι → ℕ → E → ℂ} {G : ι → E → ℂ} (lin : ∀ i, ∀ᶠ j in atTop, IsLinearMap ℂ (F i j))
    (lG : ∀ i, IsLinearMap ℂ (G i)) (conv : ∀ i v, Tendsto (fun j => F i j v) atTop (𝓝 (G i v))) (sep : ∀ v, (∀ i, G i v = 0) → v = 0)
    {V : ℕ → E} (hV : ∀ i, Tendsto (fun j => F i j (V j)) atTop (𝓝 0)) (ℓ : E →ₗ[ℂ] ℂ) : Tendsto (fun j => ℓ (V j)) atTop (𝓝 0) := by
  let e := (Module.finBasis ℂ E).equivFun
  let x : ℕ → (Fin (Module.finrank ℂ E) → ℂ) := fun j => e (V j)
  have x0 : Tendsto x atTop (𝓝 0) := by
    by_contra n
    rw [Metric.tendsto_atTop] at n
    push_neg at n
    obtain ⟨ε, ε0, hn⟩ := n
    have fr : ∃ᶠ j in atTop, ε ≤ ‖x j‖ := by
      rw [frequently_atTop]
      intro N
      obtain ⟨j, hj, h⟩ := hn N
      exact ⟨j, hj, by simpa using h⟩
    obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop fr
    have pos (k : ℕ) : ‖x (φ k)‖ ≠ 0 := (ε0.trans_le (hφ' k)).ne'
    let u : ℕ → (Fin (Module.finrank ℂ E) → ℂ) := fun k => ((‖x (φ k)‖⁻¹ : ℝ) : ℂ) • x (φ k)
    have hu (k : ℕ) : u k ∈ Metric.sphere (0 : Fin (Module.finrank ℂ E) → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (pos k)]
    obtain ⟨w, hw, ψ, hψ, lim⟩ := (isCompact_sphere _ _).tendsto_subseq hu
    have t : Tendsto (fun k => φ (ψ k)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    have zero : e.symm w = 0 := sep _ fun i => by
      have l1 : Tendsto (fun k => F i (φ (ψ k)) (e.symm (u (ψ k)))) atTop (𝓝 (G i (e.symm w))) :=
        pair_limit (F := fun k => F i (φ (ψ k))) (t.eventually (lin i)) (lG i) (fun v => (conv i v).comp t) fun ℓ' =>
          ((LinearMap.continuous_of_finiteDimensional (ℓ' ∘ₗ e.symm.toLinearMap)).tendsto w).comp lim
      have l2 : Tendsto (fun k => F i (φ (ψ k)) (e.symm (u (ψ k)))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun k => ε⁻¹ * ‖F i (φ (ψ k)) (V (φ (ψ k)))‖) ?_ ?_
        · filter_upwards [t.eventually (lin i)] with k hk
          have : e.symm (u (ψ k)) = ((‖x (φ (ψ k))‖⁻¹ : ℝ) : ℂ) • V (φ (ψ k)) := by
            rw [map_smul]; simp [x]
          rw [this, hk.map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ ε0 (hφ' _)) (norm_nonneg _)
        · simpa using ((hV i).comp t).norm.const_mul ε⁻¹
      exact tendsto_nhds_unique l1 l2
    have : w = 0 := by simpa using congrArg e zero
    rw [this] at hw
    simp at hw
  have := (LinearMap.continuous_of_finiteDimensional (ℓ ∘ₗ e.symm.toLinearMap)).tendsto 0 |>.comp x0
  simpa [x, Function.comp_def] using this

end Shell
