import ChargeLimit.ContactLocal
import SchwartzKernel.Basic

/-! The two tests for necessity cost at most a fixed power of the
inverse mesh and a fixed power of the period, respectively. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u β : ι → ℝ} {z : ι → ℂ}
variable {c : SU2 → ℝ} {i k : Fin 4} {A B : ι → ℂ}
variable {m j : ℕ}

open SchwartzKernel

namespace Blind
variable {a : ℝ}

def zoom (ha : 0 < a) : Points 2 ≃L[ℝ] Points 2 where
  toFun x := a⁻¹ • x
  invFun x := a • x
  left_inv := smul_inv_smul₀ ha.ne'
  right_inv := inv_smul_smul₀ ha.ne'
  map_add' := smul_add _
  map_smul' _ _ := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def shrink (ha : 0 < a) : 𝓢(Points 2,ℂ) →L[ℂ] 𝓢(Points 2,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (zoom ha)

lemma shrink_apply (ha : 0 < a) (g : 𝓢(Points 2,ℂ)) (y : Points 2) :
    shrink ha g y = g (a⁻¹ • y) := rfl

theorem shrink_cost (ha : 0 < a) (ha' : a ≤ 1) (g : 𝓢(Points 2,ℂ)) (m : ℕ) :
    sn m (shrink ha g) ≤ (a⁻¹)^m * sn m g := by
  let M := (zoom ha).toContinuousLinearMap
  have hm (x : Points 2) : ‖M x‖ = a⁻¹ * ‖x‖ := by
    change ‖a⁻¹ • x‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
  have hb : ‖M‖ ≤ a⁻¹ := M.opNorm_le_bound (by positivity) fun x => (hm x).le
  have hl : 1 ≤ a⁻¹ := one_le_inv₀ ha |>.mpr ha'
  have := sn_nonneg m g
  refine sn_le (by positivity) fun p hp q hq x => ?_
  have hx : ‖x‖ ≤ ‖M x‖ := by rw [hm]; exact le_mul_of_one_le_left (norm_nonneg _) hl
  have he : ⇑(shrink ha g) = ⇑g ∘ M := rfl
  have hd : ‖iteratedFDeriv ℝ q (shrink ha g) x‖ ≤
      ‖iteratedFDeriv ℝ q g (M x)‖ * ‖M‖^q := by
    rw [he,M.iteratedFDeriv_comp_right (g.smooth ⊤) x (by exact_mod_cast le_top)]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (iteratedFDeriv ℝ q g (M x)).norm_compContinuousLinearMap_le (fun _ => M)
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx p) hd (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc,mul_comm ((a⁻¹)^m)]
  exact mul_le_mul (le_sn hp hq g (M x))
    ((pow_le_pow_left₀ (norm_nonneg _) hb _).trans (pow_le_pow_right₀ hl hq))
    (by positivity) this

end Blind
end ChargeLimit.Contact
