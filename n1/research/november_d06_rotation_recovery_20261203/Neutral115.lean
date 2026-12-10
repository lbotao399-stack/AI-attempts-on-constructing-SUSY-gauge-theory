import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! D06 R115: finite positive-weight transfer null and exact center/force algebra.
This file does not formalize Haar, Berezin, trace-class operators or the original
Wilson–Majorana construction. -/
open scoped BigOperators
namespace D06R115Neutral

theorem positive_weight_null (I : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ I, 0 < w i)
    (hzero : ∑ i ∈ I, w i * (z i)^2 = 0) :
    ∀ i ∈ I, z i = 0 := by
  intro i hi
  have hterm : w i * (z i)^2 ≤ ∑ j ∈ I, w j * (z j)^2 :=
    Finset.single_le_sum (fun j hj => mul_nonneg (le_of_lt (hw j hj)) (sq_nonneg _)) hi
  rw [hzero] at hterm
  by_contra hne
  have hsq : 0 < (z i)^2 := sq_pos_of_ne_zero hne
  exact (not_lt_of_ge hterm) (mul_pos (hw i hi) hsq)

theorem native_score_algebra (B F β : ℝ) (I : Finset ι)
    (J DJ DE : ι → ℝ)
    (hCas : ∑ i ∈ I, DJ i = -(2*B))
    (hForce : F = ∑ i ∈ I, (β * J i * DE i + (J i)^2)) :
    ∑ i ∈ I, (DJ i + J i * (-β * DE i - J i)) = -2*B-F := by
  calc
    _ = (∑ i ∈ I, DJ i) - (∑ i ∈ I, (β * J i * DE i + (J i)^2)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = -2*B-F := by rw [hCas, ← hForce]; ring

theorem center_scalar_force (A q qbar B Bbar F Fbar : ℝ)
    (hE : A*q-B=6) (hEbar : A*qbar-Bbar=6)
    (hF : 2*B = -F) (hFbar : 2*Bbar = -Fbar) :
    2*A*(q-qbar) = -(F-Fbar) := by linarith

theorem center_traceless_force (b B f F bbar Bbar fbar Fbar : ℝ)
    (hb : 2*b = -f) (hB : 2*B = -F)
    (hbb : 2*bbar = -fbar) (hBb : 2*Bbar = -Fbar) :
    2 * ((b-B/4) - (bbar-Bbar/4)) = -((f-F/4) - (fbar-Fbar/4)) := by
  linarith

theorem padded_entries (d A q F : ℝ) (hd : 0 < d)
    (h : (d * (2*A*q)) = -(d*F)) : 2*A*q = -F := by
  have hmul : d * (2*A*q + F) = 0 := by linarith
  have hzero := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hd)
  linarith

theorem fixed_order_raw_jet (v d1 d2 : ℝ) :
    2 * (d1^2 + 2*v*d2) = 2*d1^2 + 4*v*d2 := by ring

#print axioms positive_weight_null
#print axioms native_score_algebra
#print axioms center_scalar_force
#print axioms center_traceless_force
#print axioms padded_entries
#print axioms fixed_order_raw_jet
end D06R115Neutral
