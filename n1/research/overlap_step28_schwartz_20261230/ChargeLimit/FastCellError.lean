import ChargeLimit.FastAverage

/-! Oscillation on a single cell bounds the difference between a
point sample of the entire sum and its covered integral. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {d j m : ℕ} {K R : ℝ} {f : 𝓢(Points k,ℂ)} {u : Points k}

theorem mesh_le {E : ℝ} (ha : 0 < a)
    (h : ∀ w ∈ cell a 0, ‖offset N a f (u+w) - offset N a f u‖ ≤ E) :
    ‖offset N a f u - ∫ y, tiled N a f u y‖ ≤ E := by
  let G := (cell a (0:Points k)).indicator (fun _ => offset N a f u)
  have hG : Integrable G := block_integrable _ _ _
  have hI : (∫ w, scan N a f u w - G w) =
      (a:ℂ)^(4*k) * ((∫ y, tiled N a f u y) - offset N a f u) := by
    rw [integral_sub (scan_integrable _ _ _ _) hG,scan_integral,mul_sub]
    unfold G
    rw [block_integral ha]
  have hv : Integrable ((cell a (0:Points k)).indicator (fun _ => E)) :=
    (integrableOn_const (C:=E) (show volume (cell a (0:Points k)) ≠ ⊤ by
      rw [volume_cell]; finiteness)).integrable_indicator (cell_measurable _ _)
  have he : ‖∫ w, scan N a f u w - G w‖ ≤
      ∫ w, (cell a (0:Points k)).indicator (fun _ => E) w := by
    refine norm_integral_le_of_norm_le hv (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ cell a 0
    · simp only [scan,G,indicator_of_mem hw]
      exact h w hw
    simp only [scan,G,indicator_of_notMem hw,sub_zero,norm_zero,le_refl]
  rw [hI,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,norm_sub_rev,
    integral_indicator_const E (cell_measurable _ _),measureReal_def,volume_cell,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal ha.le,smul_eq_mul] at he
  exact le_of_mul_le_mul_left he (pow_pos ha _)

end ChargeLimit.Cubes
