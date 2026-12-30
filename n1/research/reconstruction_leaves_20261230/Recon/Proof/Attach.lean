import Recon.Stmt.Tube
import SchwartzKernel.Wave

/-! # Proof of `Attach`

`(a, d) ↦ ρ a * P d` is a Schwartz function on a product, continuous in `P`. Its composition with an injective linear map is one too. -/

noncomputable section

open scoped ContDiff SchwartzMap
open GoT GoT.Theory SchwartzKernel

namespace Recon.Proof

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Composition with a linear map of norm at most one does not increase the derivatives. -/
theorem norm_jet_comp_le (L : U →L[ℝ] V) (hL : ‖L‖ ≤ 1) (f : 𝓢(V, ℂ)) (n : ℕ) (x : U) :
    ‖iteratedFDeriv ℝ n (fun x => f (L x)) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  have h := L.iteratedFDeriv_comp_right (f.smooth ⊤) x (i := n) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hL)

theorem tensor_bound (ρ : 𝓢(V, ℂ)) (P : 𝓢(W, ℂ)) (k n : ℕ) (x : V × W) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : V × W => ρ x.1 * P x.2) x‖ ≤
      2 ^ n * (2 ^ max k n * sn (max k n) ρ * 2 ^ max k n) * sn (max k n) P := by
  set m := max k n
  have a0 : 0 < (1 + ‖x.1‖) ^ k := by positivity
  have d0 : 0 < (1 + ‖x.2‖) ^ k := by positivity
  have h1 (i) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i (fun x : V × W => ρ x.1) x‖ ≤ 2 ^ m * sn m ρ / (1 + ‖x.1‖) ^ k := by
    rw [le_div_iff₀' a0]
    exact (mul_le_mul_of_nonneg_left (norm_jet_comp_le (.fst ℝ V W) (ContinuousLinearMap.norm_fst_le ..) ρ i x) a0.le).trans
      (pow_le_sn (le_max_left _ _) (hi.trans (le_max_right _ _)) ρ x.1)
  have h2 (i) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i (fun x : V × W => P x.2) x‖ ≤ 2 ^ m * sn m P / (1 + ‖x.2‖) ^ k := by
    rw [le_div_iff₀' d0]
    exact (mul_le_mul_of_nonneg_left (norm_jet_comp_le (.snd ℝ V W) (ContinuousLinearMap.norm_snd_le ..) P i x) d0.le).trans
      (pow_le_sn (le_max_left _ _) (hi.trans (le_max_right _ _)) P x.2)
  have hx : ‖x‖ ^ k ≤ (1 + ‖x.1‖) ^ k * (1 + ‖x.2‖) ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) (max_le ?_ ?_) k <;>
      nlinarith [norm_nonneg x.1, norm_nonneg x.2, mul_nonneg (norm_nonneg x.1) (norm_nonneg x.2)]
  have h := product_bound ((ρ.smooth ⊤).comp contDiff_fst) ((P.smooth ⊤).comp contDiff_snd) x h1 h2
  refine (mul_le_mul hx h (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

/-- `(a, d) ↦ ρ a * P d`, continuous in `P`. -/
def tensor (ρ : 𝓢(V, ℂ)) : 𝓢(W, ℂ) →L[ℂ] 𝓢(V × W, ℂ) :=
  SchwartzMap.mkCLM (fun P x => ρ x.1 * P x.2) (fun P Q x => by simp [mul_add]) (fun c P x => by simp [mul_left_comm])
    (fun P => ((ρ.smooth ⊤).comp contDiff_fst).mul ((P.smooth ⊤).comp contDiff_snd)) fun p =>
      ⟨_, _, by have := sn_nonneg (max p.1 p.2) ρ; positivity, fun P x => tensor_bound ρ P p.1 p.2 x⟩

theorem tensor_apply (ρ : 𝓢(V, ℂ)) (P : 𝓢(W, ℂ)) (x : V × W) : tensor ρ P x = ρ x.1 * P x.2 := rfl

/-- The same after an injective linear map. -/
theorem exists_tensor_comp [FiniteDimensional ℝ U] (ρ : 𝓢(V, ℂ)) (L : U →L[ℝ] V × W) (hL : ∀ u, L u = 0 → u = 0) :
    ∃ A : 𝓢(W, ℂ) →L[ℂ] 𝓢(U, ℂ), ∀ P u, A P u = ρ (L u).1 * P (L u).2 := by
  obtain ⟨K, -, hK⟩ := (L : U →ₗ[ℝ] V × W).exists_antilipschitzWith (LinearMap.ker_eq_bot'.mpr hL)
  exact ⟨SchwartzMap.compCLMOfAntilipschitz ℂ L.hasTemperateGrowth hK ∘L tensor ρ, fun P u => rfl⟩

end Recon.Proof

namespace Recon

open Proof

theorem attach : Attach := fun n ρ => by
  let L : (Fin (n + 1) → E4) →L[ℝ] E4 × (Fin n → E4) :=
    (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.pi fun j => .proj j.succ - .proj j.castSucc)
  refine exists_tensor_comp ρ L fun y hy => funext fun j => ?_
  induction j using Fin.induction with
  | zero => exact congrArg Prod.fst hy
  | succ j ih => exact (sub_eq_zero.mp (congrFun (congrArg Prod.snd hy) j)).trans ih

example : Attach := attach

end Recon
