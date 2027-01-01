import Mathlib

/-! Transfer and commutator estimates in dimensionless variables. The radius of the high transfer cut is independent of the low transfer split. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
/-- A value of a compressed field on a band. The order is five for the hook,
six for its first derivative. Only strictly positive energies are used. -/
def scaled (B : ℝ → ℝ) (k : ℕ) (E : ℝ) : ℝ := B E / E^k

def Low (B G : ℝ → ℝ) (A e : ℝ) : Prop :=
  ∀ E, 0 < E → E ≤ e → ∀ y : ℝ, 1 ≤ y →
    scaled B 5 E ≤ A * (1 / y^3 + y^2 * scaled G 6 E)

/-- An exponent n in this convention means decay L^(-n) *after* the
four powers of volume, so the corresponding original exponent is n + 4. -/
def High (B G : ℝ → ℝ) (K e : ℝ) (n : ℕ) : Prop :=
  ∀ E, 0 < E → E ≤ e → ∀ L : ℝ, 4 ≤ L →
    scaled G 6 (E/2) ≤ K * (L^4 * (scaled B 5 E)^2 + 1 / L^n)

def Seed (B : ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ E, 0 < E ∧ E ≤ e ∧ scaled B 5 E ≤ ε

theorem seed_of_limit {B : ℝ → ℝ} {e : ℝ} (he : 0 < e)
    (h : Tendsto (scaled B 5) (𝓝[>] 0) (𝓝 0)) : Seed B e := by
  intro ε p
  have u : ∀ᶠ E : ℝ in 𝓝[>] 0, E < e := eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds he)
  have v : ∀ᶠ E : ℝ in 𝓝[>] 0, 0 < E := self_mem_nhdsWithin
  obtain ⟨E,q,r,s⟩ := (v.and (u.and (h.eventually (gt_mem_nhds p)))).exists
  exact ⟨E,q,r.le,s.le⟩

theorem high_weaken {B G : ℝ → ℝ} {K e : ℝ} {m n : ℕ} (k : 0 ≤ K)
    (h : High B G K e m) (hn : n ≤ m) : High B G K e n := by
  intro E p q L t
  have u : 1 ≤ L := by linarith
  have v := one_div_le_one_div_of_le (pow_pos (show 0 < L by linarith) n)
    (pow_le_pow_right₀ u hn)
  exact (h E p q L t).trans (mul_le_mul_of_nonneg_left (add_le_add_right v _) k)

end
end TargetStressDecay

#print axioms TargetStressDecay.scaled
#print axioms TargetStressDecay.Low
#print axioms TargetStressDecay.High
#print axioms TargetStressDecay.Seed
#print axioms TargetStressDecay.seed_of_limit
#print axioms TargetStressDecay.high_weaken
