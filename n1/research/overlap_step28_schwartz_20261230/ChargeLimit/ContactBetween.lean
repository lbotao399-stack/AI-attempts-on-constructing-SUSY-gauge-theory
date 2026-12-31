import ChargeLimit.ContactBlind
import ChargeLimit.ContactDilation

/-! The probe in an empty time slice has zero finite reading and
continuum trace proportional to a⁴. -/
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

open SchwartzKernel MeasureTheory

namespace Blind
variable {a : ℝ}

lemma grid_zero (N : ℕ+) (a : ℝ) (g : 𝓢(Points 2,ℂ))
    (h : ∀ x : Lattice N, g (fun _ => position a x) = 0) :
    Cubes.quadrature N a (Cubes.diagonal g) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  change (a:ℂ)^(4*1) * g (fun _ => position a (x 0)) = 0
  rw [h,mul_zero]

lemma shrink_gap (N : ℕ+) (ha : 0 < a) :
    Cubes.quadrature N a (Cubes.diagonal (shrink ha seed)) = 0 := by
  refine grid_zero _ _ _ fun x => ?_
  by_contra hh
  have he := seed_gap (x:=a⁻¹ • position a x) hh
  have hz : (a⁻¹ • position a x) 0 = (((x 0).valMinAbs:ℤ):ℝ) := by
    change a⁻¹ * (a * _) = _
    exact inv_mul_cancel_left₀ ha.ne' _
  rw [hz] at he
  have h0 : 0 < (x 0).valMinAbs := Int.cast_pos.mp he.1
  have h1 : (1:ℝ) ≤ ((x 0).valMinAbs:ℝ) := by
    simpa only [Int.cast_one] using
      (Int.cast_le (R:=ℝ)).mpr (show 1 ≤ (x 0).valMinAbs by omega)
  exact (not_lt_of_ge h1) he.2

lemma shrink_trace (ha : 0 < a) (g : 𝓢(Points 2,ℂ)) :
    delta (shrink ha g) = (a:ℂ)^4 * delta g := by
  let p := fun y : Paper.Space => g (fun _ => y)
  have he : Module.finrank ℝ Paper.Space = 4 := by simp [Paper.Space]
  rw [delta_apply,delta_apply]
  change (∫ y : Paper.Space, shrink ha g (fun _ => y)) =
    (a:ℂ)^4 * ∫ y, p y
  change (∫ y, p (a⁻¹ • y)) = _
  rw [Measure.integral_comp_inv_smul_of_nonneg _ p ha.le,he,Complex.real_smul,Complex.ofReal_pow]

end Blind
end ChargeLimit.Contact
