import TargetStressDecay.Annuli

/-! Account separately for small intermediate energies and the transfer tail. The factor 64 converts the derivative norm from E to E/2. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
def Commutator (B G : ℝ → ℝ) (a b e : ℝ) (m N : ℕ) : Prop :=
  ∀ E, 0 < E → E ≤ e → ∀ L : ℝ, 4 ≤ L →
    G (E/2) ≤ a * (L/E)^4 * B E^2 +
      b * (L/E)^4 * E^10 / L^N * ∑' j, shell m N j

def highCost (a b : ℝ) (m : ℕ) := 64 * max a (b * (2^(2*m)*2))

theorem summed_at {B G : ℝ → ℝ} {a b E L : ℝ} {m n : ℕ}
    (h : G (E/2) ≤ a * (L/E)^4 * B E^2 +
      b * (L/E)^4 * E^10 / L^(n+4) * ∑' j, shell m (n+4) j)
    (hb : 0 ≤ b) (l : 2*m < n+4) (p : 0 < E) (u : 4 ≤ L) :
    scaled G 6 (E/2) ≤ highCost a b m * (L^4 * (scaled B 5 E)^2 + 1 / L^n) := by
  have z : 0 < L := by linarith
  unfold scaled
  have t := (shell_sum l).2
  let K := max a (b * (2^(2*m)*2))
  have k : b * (∑' j, shell m (n+4) j) ≤ K :=
    (mul_le_mul_of_nonneg_left t hb).trans (le_max_right _ _)
  apply (div_le_iff₀ (by positivity : 0 < (E/2)^6)).mpr
  apply h.trans
  calc
    _ = a * ((L/E)^4 * B E^2) + (b * (∑' j, shell m (n+4) j)) *
        ((L/E)^4 * E^10 / L^(n+4)) := by ring
    _ ≤ K * ((L/E)^4 * B E^2) + K * ((L/E)^4 * E^10 / L^(n+4)) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right k (by positivity))
    _ = (64*K) * (L^4 * (B E / E^5)^2 + 1 / L^n) * (E/2)^6 := by
      rw [pow_add L]; field_simp; ring

theorem high_summed {B G : ℝ → ℝ} {a b e : ℝ} {m n : ℕ}
    (h : Commutator B G a b e m (n+4)) (hb : 0 ≤ b) (l : 2*m < n+4) :
    High B G (highCost a b m) e n :=
  fun E p q L u => summed_at (h E p q L u) hb l p u

theorem high_cost_nonneg {a b : ℝ} (h : 0 ≤ a) (m : ℕ) : 0 ≤ highCost a b m :=
  mul_nonneg (by norm_num) (h.trans (le_max_left _ _))

end
end TargetStressDecay

#print axioms TargetStressDecay.Commutator
#print axioms TargetStressDecay.highCost
#print axioms TargetStressDecay.summed_at
#print axioms TargetStressDecay.high_summed
#print axioms TargetStressDecay.high_cost_nonneg
