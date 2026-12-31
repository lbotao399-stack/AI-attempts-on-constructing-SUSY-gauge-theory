import ChargeLimit.CrossVector

/-! In a curvature letter retain the full color norm. The diagonal
contributes zero to all three estimates. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

open Finite (MatrixZ letters mixed)
open MassBound (price row bill)
variable {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

theorem Jet.strength (h : Jet t⁻¹ d X b) (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 < t)
    (hc : IsCutoff κ) (hu : wilsonWeight β κ U ≠ 0)
    (x : Lattice N) (i j α : Fin 4) :
    Jet t⁻¹ (d+2*t) (X * latticeField x U (.strength i j α))
      (b * price t⁻¹ (.strength i j α)) := by
  by_cases e : i = j
  · rw [price,if_pos e,e,Finite.lattice_diagonal,mul_zero,mul_zero]
    exact Jet.zero _ _ _
  rw [← Minor.strength_exact,price,if_neg e]
  have hh := h.vector hb hd (inv_pos.mpr ht).le (mul_inv_cancel₀ ht.ne')
    (Minor.strengthVec x U i j α)
  refine hh.mono (by positivity) (by positivity) (by linarith) ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr ht).le) hb
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Minor.strength_sq]
  exact (Contact.energy_upper _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (wilson_small hc hu _ _ _ e) 2)

end ChargeLimit.Cross
