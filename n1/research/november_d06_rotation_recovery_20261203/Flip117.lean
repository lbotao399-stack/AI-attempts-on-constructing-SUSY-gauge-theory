import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

namespace Flip117

-- Exact ordered CAR reordering. The two identities are finite algebra only.
theorem reordered_joint {R : Type*} [Ring R] (u v us vs g : R)
    (hm : us * v + v * us = g) (ha : us * vs + vs * us = 0) :
    (u * us) * (v * vs) = u * v * vs * us + u * g * vs := by
  have h1 : us * v = g - v * us := eq_sub_of_add_eq hm
  have h2 : us * vs = - (vs * us) := eq_neg_of_add_eq_zero_left ha
  calc
    (u * us) * (v * vs) = u * (us * v) * vs := by noncomm_ring
    _ = u * (g - v * us) * vs := by rw [h1]
    _ = u * g * vs - u * v * (us * vs) := by noncomm_ring
    _ = u * g * vs - u * v * (-(vs * us)) := by rw [h2]
    _ = u * v * vs * us + u * g * vs := by noncomm_ring

theorem disjoint_cp_order {R : Type*} [Ring R] (a b ast bst C : R)
    (h1 : a * b = -(b * a)) (h2 : bst * ast = -(ast * bst)) :
    a * b * C * bst * ast = b * a * C * ast * bst := by
  calc
    a * b * C * bst * ast = (a * b) * C * (bst * ast) := by noncomm_ring
    _ = (-(b * a)) * C * (-(ast * bst)) := by rw [h1, h2]
    _ = b * a * C * ast * bst := by noncomm_ring

theorem joint_replacement_of_maps {S : Type*} (sx sy fx fy : S → S) (C : S)
    (hx : sx C = fx C) (hy : sy C = fy C)
    (hcomm : ∀ v, sx (fy v) = fy (sx v)) :
    sx (sy C) = fy (fx C) := by rw [hy, hcomm, hx]

theorem metric_involution {R : Type*} [Ring R] (T a ast : R)
    (h : T * a = ast * T) (ha : a * a = 1) : ast * T * a = T := by
  rw [← h, mul_assoc, ha, mul_one]

theorem flip_metric_expansion {R : Type*} [Ring R] (a b ast bst : R) :
    (a + b) * (ast + bst) + (a - b) * (ast - bst) =
      2 * (a * ast + b * bst) := by noncomm_ring

-- Matrix identities on arbitrary noncommuting coefficients (scaled form).
theorem conjugation_creation {R : Type*} [Ring R] (B Binv W cdag A c : R)
    (hB : Binv * B = 1) (hW : B * W = cdag + A * c) :
    W = Binv * cdag + Binv * A * c := by
  calc
    W = Binv * (B * W) := by rw [← mul_assoc,hB,one_mul]
    _ = Binv * (cdag + A*c) := by rw [hW]
    _ = Binv * cdag + Binv * A * c := by noncomm_ring

theorem conjugation_annihilation {R : Type*} [Ring R]
    (W V B Binv c cdag A Ast : R)
    (hW : W = Binv * cdag + Binv * A * c)
    (hV : V = B * c + Ast * W) :
    V = B * c + Ast * Binv * cdag + Ast * Binv * A * c := by
  rw [hV,hW]; noncomm_ring

theorem two_state_offdiag (x : ℝ) : (4*x-x)/2 = (3/2)*x := by ring

theorem hard_pi_ratio : (1 - (1/3 : ℝ)^2)/(1 + (1/3 : ℝ))^2 = 1/2 := by norm_num

theorem comparator_lower (M p q : ℝ) (hM : 0 ≤ M) (hp : 1/3 ≤ p)
    (_hq : 0 ≤ q) (hq2 : q ≤ 1/3) :
    M/4 ≤ (9/4)*M*p*(1-q)/2 := by
  have h1 : 0 ≤ p - 1/3 := by linarith
  have h2 : 0 ≤ (1-q) - 2/3 := by linarith
  have h3 : 0 ≤ M * (p-1/3) := mul_nonneg hM h1
  have h4 : 0 ≤ M * ((1-q)-2/3) := mul_nonneg hM h2
  have h5 : 0 ≤ M * (p-1/3) * ((1-q)-2/3) := mul_nonneg h3 h2
  nlinarith

#print axioms reordered_joint
#print axioms disjoint_cp_order
#print axioms joint_replacement_of_maps
#print axioms metric_involution
#print axioms flip_metric_expansion
#print axioms conjugation_creation
#print axioms conjugation_annihilation
#print axioms two_state_offdiag
#print axioms hard_pi_ratio
#print axioms comparator_lower

end Flip117
