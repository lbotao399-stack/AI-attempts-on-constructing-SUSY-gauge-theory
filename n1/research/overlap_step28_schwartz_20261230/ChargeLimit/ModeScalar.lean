import ChargeLimit.ModeSymbol

/-! Global control of the scalar coefficient and the error in the odd speed. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

lemma Unitary.radius_bound (h : Unitary z) : radius z ≤ 1 + defect z := by
  have hn : 0 ≤ ∑ i, decrement z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [h.radius_sq,h.energy_eq,h.nonneg,h.one_le]

lemma scalar_eq (h : 0 < radius z) :
    scalar z = (radius z - 1 + defect z) / radius z := by
  rw [scalar,mass]
  field_simp
  ring

theorem Unitary.scalar_bound (h : Unitary z) :
    defect z / (1 + defect z) ≤ scalar z ∧ scalar z ≤ 2 * defect z := by
  rw [scalar_eq h.pos]
  constructor
  · exact (div_le_div_of_nonneg_left h.nonneg h.pos h.radius_bound).trans
      (div_le_div_of_nonneg_right (by linarith [h.one_le]) h.pos.le)
  rw [div_le_iff₀ h.pos]
  nlinarith [h.radius_bound,h.one_le,h.nonneg]

theorem Unitary.vector_bound (h : Unitary z) (i : Fin 4) :
    |vector z i - sine z i| ≤ |sine z i| * (defect z ^ 2 / 2) := by
  have he : vector z i - sine z i = -(sine z i * (radius z - 1)) / radius z := by
    rw [vector]
    have hp := h.pos
    field_simp
    ring
  rw [he,abs_div,abs_neg,abs_mul,abs_of_pos h.pos,abs_of_nonneg (sub_nonneg.mpr h.one_le)]
  exact (div_le_self (by exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr h.one_le)) h.one_le).trans
    (mul_le_mul_of_nonneg_left h.quartic (abs_nonneg _))

lemma Unitary.norm_eq (h : Unitary z) :
    scalar z ^ 2 + ∑ i, vector z i ^ 2 = 2 * scalar z := by
  simp only [vector,div_pow,← Finset.sum_div,scalar]
  have hp := h.pos
  have hq := h.radius_sq
  rw [energy] at hq
  field_simp
  nlinarith

end ChargeLimit.Dispersion
