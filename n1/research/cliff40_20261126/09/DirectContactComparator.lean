import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NoncommRing

namespace DirectContactComparator

theorem pin_weight (L : ℝ) (h : 3 ≤ L) :
    4/(L^3*(L^2-1)) ≤ 2/(L-1) := by
  have h1 : 0 < L-1 := by linarith
  have hLp : 0 < L := by linarith
  have hL2 : 1 < L^2 := by nlinarith [sq_nonneg (L-3)]
  have h2 : 0 < L^3*(L^2-1) := mul_pos (pow_pos hLp _) (sub_pos.mpr hL2)
  apply (div_le_div_iff₀ h2 h1).2
  have hL3 : 2 ≤ L^3 := calc
    2 ≤ L := by linarith
    _ ≤ L*L^2 := by nlinarith [mul_nonneg hLp.le (sub_nonneg.mpr hL2.le)]
    _ = L^3 := by ring
  have h3 : 2 ≤ L^3*(L+1) := calc
    2 ≤ L^3 := hL3
    _ ≤ L^3*(L+1) := by nlinarith [mul_nonneg (pow_nonneg hLp.le 3) hLp.le]
  calc
    4*(L-1) ≤ (2*(L^3*(L+1)))*(L-1) :=
      mul_le_mul_of_nonneg_right (by linarith) h1.le
    _ = 2*(L^3*(L^2-1)) := by ring

theorem energy_comparator (L X Y : ℝ) (hL : 3 ≤ L) (hX : 0 ≤ X) :
    32*X+4*L^2*Y ≤ 4*L^2*((2/(L-1))*X+Y) := by
  have hd : 0 < L-1 := by linarith
  have hh : 32 ≤ 4*L^2*(2/(L-1)) := by
    have he : 4*L^2*(2/(L-1)) = 8*L^2/(L-1) := by ring
    rw [he]
    apply (le_div_iff₀ hd).2
    nlinarith [sq_nonneg (L-2)]
  calc
    _ ≤ (4*L^2*(2/(L-1)))*X+4*L^2*Y :=
      add_le_add (mul_le_mul_of_nonneg_right hh hX) le_rfl
    _ = _ := by ring

theorem contact_d (L : ℝ) (hL : 3 ≤ L) :
    (1-2/(L-1))/(L*(2/(L-1))) = (L-3)/(2*L) := by
  have p : L ≠ 0 := by linarith
  have q : L-1 ≠ 0 := by linarith
  field_simp [p,q]
  ring

/-- An exact abstract one-sided relation is equivalent to the fee;
no inverses of X or Y are used. -/
theorem fee_relation {R : Type*} [Ring R] (X Y d : R)
    (h : (1+d*X)*Y = X) : X-Y = d*X*Y := by
  rw [add_mul, one_mul] at h
  calc
    X-Y = (Y+d*X*Y)-Y := congrArg (fun z : R => z-Y) h.symm
    _ = _ := by abel

/-- Restores a true two-sided inverse without assuming X or Y invertible. -/
theorem corrected_inverse {R : Type*} [Ring R] (X Y d : R)
    (h1 : X-Y = d*X*Y) (h2 : X-Y = d*Y*X)
    (hcX : X*d=d*X) (hcY : Y*d=d*Y) :
    (1+d*X)*(1-d*Y)=1 ∧ (1-d*Y)*(1+d*X)=1 := by
  have pX : d*X*d*Y = d*(d*X*Y) := calc
    _ = d*(X*d)*Y := by noncomm_ring
    _ = d*(d*X)*Y := by rw [hcX]
    _ = _ := by noncomm_ring
  have pY : d*Y*d*X = d*(d*Y*X) := calc
    _ = d*(Y*d)*X := by noncomm_ring
    _ = d*(d*Y)*X := by rw [hcY]
    _ = _ := by noncomm_ring
  constructor
  · calc
      _ = 1+d*X-d*Y-d*X*d*Y := by noncomm_ring
      _ = 1+d*X-d*Y-d*(X-Y) := by rw [pX, ← h1]
      _ = 1 := by noncomm_ring
  · calc
      _ = 1+d*X-d*Y-d*Y*d*X := by noncomm_ring
      _ = 1+d*X-d*Y-d*(X-Y) := by rw [pY, ← h2]
      _ = 1 := by noncomm_ring

theorem scalar_mass_fee (a X : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hX : 0 ≤ X) :
    a^2*X ≤ X := by
  have h : a^2 ≤ 1 := by simpa using (sq_le_sq₀ ha (by norm_num : (0:ℝ) ≤ 1)).2 ha1
  simpa using mul_le_mul_of_nonneg_right h hX

#print axioms pin_weight
#print axioms energy_comparator
#print axioms contact_d
#print axioms fee_relation
#print axioms corrected_inverse
#print axioms scalar_mass_fee
end DirectContactComparator
