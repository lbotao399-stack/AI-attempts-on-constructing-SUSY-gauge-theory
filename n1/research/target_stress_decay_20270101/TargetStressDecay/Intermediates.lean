import TargetStressDecay.Windows

/-! Refining the intermediate energy once. In the first product the test meets the shell on its right. In the reverse product it meets the shell on its left. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
variable {R : Type*} [NormedRing R]

def bracket (S K D : R) : R := S * (K * D - D * K) * S

theorem remove_lower {S P X Y : R}
    (l : S * P = S) (r : P * S = S) (p : P * P = P) :
    S * ((P * X * P) * (P * Y * P)) * S = S * X * P * Y * S := by
  simp only [mul_assoc, r]
  rw [← mul_assoc P P, p, ← mul_assoc S P, l]

theorem refine_bracket {P K D : ℝ → R} (c : Cuts P)
    (k : Compress P K) (d : Compress P D) {x y z : ℝ} (u : 0 < x)
    (v : x ≤ y) (w : y ≤ z) :
    bracket (P x) (K z) (D z) - bracket (P x) (K y) (D y) =
      (P x * K z * (1-P y)) * (D z * P x) -
      (P x * D z) * ((1-P y) * K z * P x) := by
  have t := lt_of_lt_of_le u v
  have l := c.left x y u v
  have r := c.right x y u v
  have p := c.left y y t le_rfl
  unfold bracket
  rw [← k y z t w, ← d y z t w, mul_sub (P x) (_ * _) (_ * _), sub_mul,
    mul_sub (P x) (_ * _) (_ * _), sub_mul, remove_lower l r p, remove_lower l r p]
  noncomm_ring

theorem bound_bracket {S K D : R} {a b : ℝ} (s : ‖S‖ ≤ 1)
    (k : ‖K‖ ≤ a) (d : ‖D‖ ≤ b) : ‖bracket S K D‖ ≤ 2 * a * b := by
  have p := (norm_nonneg _).trans k
  have t := (norm_nonneg _).trans d
  unfold bracket
  apply (norm_cut s).trans
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ a*b + b*a := add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul k d (norm_nonneg _) p)) ((norm_mul_le _ _).trans
      (mul_le_mul d k (norm_nonneg _) t))
    _ = _ := by ring

theorem bound_step {S P K D : R} {a b : ℝ} (s : ‖S‖ ≤ 1)
    (l : ‖S * K * (1-P)‖ ≤ a) (r : ‖(1-P) * K * S‖ ≤ a) (d : ‖D‖ ≤ b) :
    ‖(S * K * (1-P)) * (D * S) - (S * D) * ((1-P) * K * S)‖ ≤ 2 * a * b := by
  have p := (norm_nonneg _).trans l
  have t := (norm_nonneg _).trans d
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ a*b + b*a := add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul l ((norm_cut_right s).trans d) (norm_nonneg _) p)) ((norm_mul_le _ _).trans
      (mul_le_mul ((norm_cut_left s).trans d) r (norm_nonneg _) t))
    _ = _ := by ring

end
end TargetStressDecay

#print axioms TargetStressDecay.bracket
#print axioms TargetStressDecay.remove_lower
#print axioms TargetStressDecay.refine_bracket
#print axioms TargetStressDecay.bound_bracket
#print axioms TargetStressDecay.bound_step
