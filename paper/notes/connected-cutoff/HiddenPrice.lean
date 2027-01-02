import VacuumBounds
import MassOverlap

/-! Single-plaquette bounds for a left translation of either initial link.
The weight estimate uses the exact SU(2) chord and real trace identity. -/

set_option autoImplicit false
noncomputable section
namespace Paper.Occupied
open Paper.ConnectedCutoff YM.CF
open scoped Matrix.Norms.L2Operator

def hiddenWeight (β : ℝ) (w : SU2 → ℝ) (g : SU2) : ℝ :=
  Real.exp (β/2 * (Matrix.trace g.val).re) * w g

variable {t β : ℝ} {w : SU2 → ℝ}

theorem hidden_size_left (A B C D g : SU2) (hg : size g = 3*t)
    (hp : size (A*B*(C*D)⁻¹) ≤ t) :
    2*t ≤ size ((g*A)*B*(C*D)⁻¹) ∧ size ((g*A)*B*(C*D)⁻¹) ≤ 4*t := by
  let P := A*B*(C*D)⁻¹
  change size P ≤ t at hp
  have e : (g*A)*B*(C*D)⁻¹ = g*P := by simp only [P, mul_assoc]
  rw [e]
  have h := size_mul (g*P) P⁻¹
  rw [mul_assoc, mul_inv_cancel, mul_one, size_inv] at h
  constructor
  · linarith only [hg, hp, h]
  · linarith only [hg, hp, size_mul g P]

theorem hidden_size_right (A B C D g : SU2) (hg : size g = 3*t)
    (hp : size (A*B*(C*D)⁻¹) ≤ t) :
    2*t ≤ size (A*B*((g*C)*D)⁻¹) ∧ size (A*B*((g*C)*D)⁻¹) ≤ 4*t := by
  let P := A*B*(C*D)⁻¹
  change size P ≤ t at hp
  have e : A*B*((g*C)*D)⁻¹ = P*g⁻¹ := by
    simp only [P, _root_.mul_inv_rev, mul_assoc]
  rw [e]
  have h := size_mul P⁻¹ (P*g⁻¹)
  rw [← mul_assoc, inv_mul_cancel, one_mul, size_inv, size_inv] at h
  have u := size_mul P g⁻¹
  rw [size_inv] at u
  constructor
  · linarith only [hg, hp, h]
  · linarith only [hg, hp, u]

private theorem hidden_trace_size (P : SU2) :
    size P ^ 2 = 2 - (Matrix.trace P.val).re := by
  rw [← port_chord, SU.group.chord_price, port_price]
  ring

/-- Both plaquettes may be anywhere in the enlarged ball. -/
theorem hiddenWeight_le (hβ : 0 ≤ β) (hw₁ : 0 < w 1)
    (hw : ∀ x, size x ≤ 4*t → w 1/2 ≤ w x ∧ w x ≤ 2*w 1)
    {P P' : SU2} (hp : size P ≤ 4*t) (hp' : size P' ≤ 4*t) :
    (1/4)*Real.exp (-8*β*t^2)*hiddenWeight β w P ≤ hiddenWeight β w P' := by
  have hs := pow_le_pow_left₀ (show 0 ≤ size P' from norm_nonneg _) hp' 2
  have ht : (Matrix.trace P.val).re - 16*t^2 ≤ (Matrix.trace P'.val).re := by
    linarith only [hidden_trace_size P, hidden_trace_size P', hs, sq_nonneg (size P)]
  have he : -8*β*t^2 + β/2 * (Matrix.trace P.val).re ≤
      β/2 * (Matrix.trace P'.val).re := by
    linarith only [mul_le_mul_of_nonneg_left ht (div_nonneg hβ (by norm_num : (0:ℝ) ≤ 2))]
  have hwP : 0 ≤ w P / 4 := by linarith only [hw₁, (hw P hp).1]
  have hww : w P / 4 ≤ w P' := by linarith only [(hw P hp).2, (hw P' hp').1]
  unfold hiddenWeight
  calc
    _ = Real.exp (-8*β*t^2 + β/2 * (Matrix.trace P.val).re) * (w P / 4) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr he) hww hwP (Real.exp_pos _).le

theorem hidden_price_left (A B C D g : SU2) (ht : 0 < t) (hg : size g = 3*t)
    (hp : size (A*B*(C*D)⁻¹) ≤ t) (hβ : 0 ≤ β) (hw₁ : 0 < w 1)
    (hw : ∀ x, size x ≤ 4*t → w 1/2 ≤ w x ∧ w x ≤ 2*w 1) :
    (1/4)*Real.exp (-8*β*t^2)*hiddenWeight β w (A*B*(C*D)⁻¹) ≤
      hiddenWeight β w ((g*A)*B*(C*D)⁻¹) :=
  hiddenWeight_le hβ hw₁ hw (hp.trans (by linarith only [ht]))
    (hidden_size_left A B C D g hg hp).2

theorem hidden_price_right (A B C D g : SU2) (ht : 0 < t) (hg : size g = 3*t)
    (hp : size (A*B*(C*D)⁻¹) ≤ t) (hβ : 0 ≤ β) (hw₁ : 0 < w 1)
    (hw : ∀ x, size x ≤ 4*t → w 1/2 ≤ w x ∧ w x ≤ 2*w 1) :
    (1/4)*Real.exp (-8*β*t^2)*hiddenWeight β w (A*B*(C*D)⁻¹) ≤
      hiddenWeight β w (A*B*((g*C)*D)⁻¹) :=
  hiddenWeight_le hβ hw₁ hw (hp.trans (by linarith only [ht]))
    (hidden_size_right A B C D g hg hp).2

end Paper.Occupied
end
