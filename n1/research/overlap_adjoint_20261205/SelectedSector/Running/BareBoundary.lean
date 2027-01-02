import SelectedSector.StationaryRead

/-! Finite error for the Wilson coefficient at the bare end. The
collar contributes exactly −2κ and the physical side drops out.
Use the fitted correction budget instead of a fresh one-step bound. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000


variable {x δ κ : ℝ} {M : Mesh} {i : ℕ} {T : Tuning M.oldDepth x δ κ} {Cg Cf E : ℝ}

theorem StationaryRead.bare_error (R : StationaryRead M i T Cg Cf E) :
    |T.bare - 3 / Real.pi^2 * Real.log (1 / M.spacing)| ≤
      |x + δ - 2*κ - 3 / Real.pi^2 * Real.log M.n₀| + 2*Cg + 2*Cf + 8*E +
        (M.outerRadius x - T.packet.r 0) / 4 := by
  have hf := T.endpoint
  have hg := R.increment
  have ha := abs_le.mp (le_refl |x + δ - 2*κ - 3 / Real.pi^2 * Real.log M.n₀|)
  rw [M.log_inverse,mul_add,abs_le]
  rw [abs_le] at hf hg
  constructor <;> linarith only [hf,hg,ha,R.radius]

theorem StationaryRead.ratio_error (R : StationaryRead M i T Cg Cf E) :
    ‖T.bare / Real.log (1 / M.spacing) - 3 / Real.pi^2‖ ≤
      (|x + δ - 2*κ - 3 / Real.pi^2 * Real.log M.n₀| + 2*Cg + 2*Cf + 8*E) /
        Real.log (1 / M.spacing) + M.outerRadius x / Real.log (1 / M.spacing) / 4 := by
  have hl := M.log_pos
  rw [Real.norm_eq_abs,div_sub' hl.ne',mul_comm (Real.log (1 / M.spacing)),abs_div,abs_of_pos hl]
  apply (div_le_iff₀ hl).mpr
  rw [add_mul,div_mul_cancel₀ _ hl.ne',
    show M.outerRadius x / Real.log (1 / M.spacing) / 4 * Real.log (1 / M.spacing) =
      M.outerRadius x / 4 by rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hl.ne']]
  linarith [R.bare_error,T.packet.pos 0]

#print axioms XuGap.SelectedSector.StationaryRead.bare_error
#print axioms XuGap.SelectedSector.StationaryRead.ratio_error
end XuGap.SelectedSector
