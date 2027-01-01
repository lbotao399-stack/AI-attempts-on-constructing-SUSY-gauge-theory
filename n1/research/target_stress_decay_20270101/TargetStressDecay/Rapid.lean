import TargetStressDecay.Interpolation

/-! One summable transfer estimate suffices for arbitrary orders of decay. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
def Rapid (B : ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → B x ≤ C * x^(5+M) * (1+x)^m

theorem rapid {B G : ℝ → ℝ} {e A K D : ℝ} {m n : ℕ} (a : 0 ≤ A) (k : 0 ≤ K)
    (lo : Low B G A e) (hi : High B G K e n) (hn : 21 ≤ n)
    (nonneg : ∀ E, 0 < E → 0 ≤ B E) (mono : ∀ x y, 0 < x → x ≤ y → B x ≤ B y)
    (growth : ∀ x, 0 < x → B x ≤ D * (1+x)^m) (seed : Seed B e) :
    Rapid B m := by
  intro M
  obtain ⟨E,p,_,v⟩ := dyadic a k lo (high_weaken k hi hn) nonneg seed M
  exact global_bound p (by positivity : 0 ≤ (2:ℝ)^5 * (2/E)^M)
    (fun _ u t => interpolate mono p v u t) growth

theorem small {B : ℝ → ℝ} {m : ℕ} (h : Rapid B m) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → x ≤ 1 → B x ≤ C * x^(5+M) := by
  obtain ⟨C,c,b⟩ := h M
  refine ⟨C*2^m,by positivity,fun x u v => (b _ u).trans ?_⟩
  calc
    _ ≤ C * x^(5+M) * 2^m := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show 1+x ≤ 2 by linarith) m) (by positivity)
    _ = _ := by ring

end
end TargetStressDecay

#print axioms TargetStressDecay.Rapid
#print axioms TargetStressDecay.rapid
#print axioms TargetStressDecay.small
