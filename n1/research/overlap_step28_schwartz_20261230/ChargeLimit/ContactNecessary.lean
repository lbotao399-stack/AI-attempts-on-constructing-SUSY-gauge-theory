import ChargeLimit.ContactOutside
import ChargeLimit.ContactBound

/-! Two independent polynomial restrictions forced by pointwise
boundedness of the subtracted distributions. -/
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
variable {a C : ℝ} {V : Dual} {b w : ℂ}

lemma charge (hm : ∀ g, ‖(V - b • delta) g‖ ≤ C * sn m g)
    (h : ∀ g, V g = w * Cubes.quadrature N a (Cubes.diagonal g))
    (g : 𝓢(Points 2,ℂ)) (hg : Cubes.quadrature N a (Cubes.diagonal g) = 0) :
    ‖b‖ * ‖delta g‖ ≤ C * sn m g := by
  have he := hm g
  rwa [_root_.sub_apply,h,hg,mul_zero,zero_sub,norm_neg,_root_.smul_apply,norm_smul] at he

lemma mesh (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 ≤ C)
    (hm : ∀ g, ‖(V - b • delta) g‖ ≤ C * sn m g)
    (h : ∀ g, V g = w * Cubes.quadrature N a (Cubes.diagonal g)) :
    ‖b‖ * a^(m+4) ≤ C * sn m seed / ‖delta seed‖ := by
  have he := (charge hm h _ (shrink_gap N ha)).trans
    (mul_le_mul_of_nonneg_left (shrink_cost ha ha' seed m) hc)
  rw [shrink_trace,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at he
  rw [le_div_iff₀ (norm_pos_iff.mpr seed_detects),pow_add]
  calc
    _ = a^m * (‖b‖ * (a^4 * ‖delta seed‖)) := by ring
    _ ≤ a^m * (C * ((a⁻¹)^m * sn m seed)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = C * sn m seed := by
      rw [inv_pow]
      field_simp

lemma period (ha : 0 < a) (hp : 1 ≤ (N:ℝ)*a) (hc : 0 ≤ C)
    (hm : ∀ g, ‖(V - b • delta) g‖ ≤ C * sn m g)
    (h : ∀ g, V g = w * Cubes.quadrature N a (Cubes.diagonal g)) :
    ‖b‖ * (2 / ((N:ℝ)*a))^m ≤
      2^m * (C * (2^m * (2^m * sn m seed))) / ‖delta seed‖ := by
  have he := (charge hm h _ (beyond N ha)).trans
    (mul_le_mul_of_nonneg_left (remote_cost hp m) hc)
  rw [move_trace] at he
  rw [le_div_iff₀ (norm_pos_iff.mpr seed_detects)]
  calc
    _ = (2 / ((N:ℝ)*a))^m * (‖b‖ * ‖delta seed‖) := by ring
    _ ≤ (2 / ((N:ℝ)*a))^m * (C * (((N:ℝ)*a)^m * (2^m * (2^m * sn m seed)))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [div_pow]; field_simp

end Blind
end ChargeLimit.Contact
