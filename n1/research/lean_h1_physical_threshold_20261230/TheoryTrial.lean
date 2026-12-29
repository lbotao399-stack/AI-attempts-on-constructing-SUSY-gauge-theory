import TheoryOptimal

/-!
# Normalized smooth trial vectors arbitrarily close to the edge
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem trial (h : SYM T) (M : Model T) {d : ℝ} (hd : edge M < d) :
    ∃ v : T.U.smooth, ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0 ∧ ‖(v : T.H)‖ = 1 ∧
      (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re < d := by
  have lt : ¬ EnergyFloor T d := mt (floor_le h M d).mp (not_le.mpr hd)
  unfold EnergyFloor at lt
  push_neg at lt
  obtain ⟨v, hv, val⟩ := lt
  have nz : (v : T.H) ≠ 0 := by
    intro z
    rw [z, norm_zero, inner_zero_left] at val
    simp at val
  let a := ‖(v : T.H)‖⁻¹
  have ap : 0 < a := inv_pos.mpr (norm_pos_iff.mpr nz)
  have scale : a * ‖(v : T.H)‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)
  refine ⟨(a : ℂ) • v, ?_, ?_, ?_⟩
  · rw [Submodule.coe_smul_of_tower, inner_smul_right, hv, mul_zero]
  · rw [Submodule.coe_smul_of_tower, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ap, scale]
  · rw [map_smul, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    calc
      _ = a ^ 2 * (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re := by ring
      _ < a ^ 2 * (d * ‖(v : T.H)‖ ^ 2) := mul_lt_mul_of_pos_left val (pow_pos ap _)
      _ = d := by rw [mul_left_comm, ← mul_pow, scale, one_pow, mul_one]

#print axioms GoT.Physical.trial
end GoT.Physical
