import TargetThinPressure.Odd

/-! The two complementary directions belong to the same overlap and use the original charge and seam. No choice of a database of eigenvectors enters the proof. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

theorem native_rows (cut : Lattice N) (V : GaugeField N) (h : Regular V)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    let A := charge N * overlap cut V
    let D := charge N * massive cut V t
    D⁻¹ * D = 1 ∧ (∀ i, ‖vec (A * D⁻¹) i‖ ≤ 1) ∧ (∀ i, ‖vec (t • D⁻¹) i‖ ≤ 1) := by
  intro A D
  let H := charge N * (1 - overlap cut V)
  have e : A + t • H = D := by
    dsimp only [A,H,D,massive]
    rw [mul_add,mul_smul_comm,mul_smul_comm,mul_sub,mul_one]
    module
  have unit : IsUnit D.det := by
    rw [show D = charge N * massive cut V t from rfl,det_mul]
    exact field_unit.mul (isUnit_iff_ne_zero.mpr (massive_det cut V h ht))
  have u : (charge N)ᴴ * charge N = 1 := by
    change ((onSpin (N := N) chargeConj).map star)ᵀ * onSpin chargeConj = 1
    rw [spin_conj,charge_conj,charge_transpose,neg_mul,field_square,neg_neg]
  have hp : (A + H)ᴴ * (A + H) = 1 := by
    dsimp only [A,H]
    rw [← mul_add, add_sub_cancel, mul_one,u]
  have hm : (A - H)ᴴ * (A - H) = 1 := by
    obtain ⟨W,hw,-,hW⟩ := overlap_form cut V h
    have z : overlap cut V - (1 - overlap cut V) = W := by rw [hW]; module
    dsimp only [A,H]
    rw [← mul_sub,z,gram_right,u,mul_one]
    exact hw
  have hpq := massive_rows hu ht.le hp hm (R := D⁻¹) (by rw [e, mul_nonsing_inv D unit])
  exact ⟨nonsing_inv_mul D unit,fun i => (hpq i).1,fun i => (hpq i).2⟩

theorem native_word (cut : Lattice N) (V : GaugeField N) (h : Regular V)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (P : List (Component N)) :
    ‖probe (charge N * overlap cut V) P‖ * t ^ (P.length/2) ≤
      ‖probe (charge N * massive cut V t) []‖ := by
  by_cases ho : Odd P.length
  · rw [probe_odd _ _ ho, norm_zero,zero_mul]
    exact norm_nonneg _
  have hz : P.length = 2*(P.length/2) := by
    rw [Nat.odd_iff] at ho
    omega
  have u := native_rows cut V h ht hu
  have cr : (charge N).map star = charge N := by rw [charge,spin_conj,charge_conj]
  simpa using probe_even (pairs N) cr charge_transpose field_square charge_ne
    (massive_skew cut V h t) u.1 ht.le u.2.2 _ P hz (charge_overlap cut V h)
    (b := fun _ => 1) (fun _ => le_rfl) u.2.1

end
end TargetThinPressure

#print axioms TargetThinPressure.native_rows
#print axioms TargetThinPressure.native_word
