import TargetLocalNoise.Radius

/-! Only normalized first sensitivities have a nonvanishing leading part. This estimate allows arbitrarily large pointwise errors. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def Inner (A : E → X) (z : E) (r d : ℝ) : Prop :=
  ContDiffAt ℝ 6 A z ∧ ‖fderiv ℝ A z‖ ≤ r+d ∧
  ∀ k : ℕ, 2 ≤ k → k ≤ 6 → ‖iteratedFDeriv ℝ k A z‖ ≤ d

def Outer (F : X → Y) (x : X) (M : ℝ) : Prop :=
  ContDiffAt ℝ 6 F x ∧ ∀ k : ℕ, k ≤ 6 → ‖iteratedFDeriv ℝ k F x‖ ≤ M

theorem bounded_comp {F : X → Y} {A : E → X} {z : E} {M r d : ℝ}
    (hf : Outer F (A z) M) (ha : Inner A z r d)
    {k : ℕ} (hk : k ≤ 6) {D : ℝ} (hD : r + d ≤ D)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ k → d ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (F ∘ A) z‖ ≤ 720 * M * D ^ k := by
  have m0 := (norm_nonneg _).trans (hf.2 0 (by decide))
  have d0 := ((norm_nonneg _).trans ha.2.1).trans hD
  have fac : (k.factorial : ℝ) ≤ 720 := by
    exact_mod_cast (show k.factorial ≤ 720 from Nat.factorial_le hk)
  refine (composite hf.1 ha.1 hk (fun i hi => hf.2 i (hi.trans hk))
    (D:=D) ?_).trans (by gcongr)
  intro i hi hi'
  rcases eq_or_lt_of_le hi with h|h
  · subst i
    rw [norm_iteratedFDeriv_one, pow_one]
    exact ha.2.1.trans hD
  exact (ha.2.2 i h (hi'.trans hk)).trans (hp i hi hi')

theorem high {F : X → Y} {A : E → X} {z : E} {M r d : ℝ}
    (hf : Outer F (A z) M) (ha : Inner A z r d)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {k : ℕ} (h3 : 3 ≤ k) (hk : k ≤ 6) :
    ‖iteratedFDeriv ℝ k (F ∘ A) z‖ ≤ 720 * M * (r^3 + 6 * loss d) := by
  obtain ⟨D,hD,hp,hl⟩ := radius hd hr hr' h3 hk
  have m0 := (norm_nonneg _).trans (hf.2 0 (by decide))
  exact (bounded_comp hf ha hk hD hp).trans (mul_le_mul_of_nonneg_left hl (by positivity))

theorem coarse {F : X → Y} {A : E → X} {z : E} {M r d : ℝ}
    (hf : Outer F (A z) M) (ha : Inner A z r d)
    (hd : 0 ≤ d) (hr' : r ≤ 1) {k : ℕ} (hk : k ≤ 6) :
    ‖iteratedFDeriv ℝ k (F ∘ A) z‖ ≤ 720 * M * (1+d) ^ k := by
  refine bounded_comp hf ha hk (by linarith) ?_
  intro i hi _
  exact (show d ≤ (1+d)^1 by linarith).trans
    (pow_le_pow_right₀ (by linarith) hi)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.Inner
#print axioms TargetLocalNoise.Outer
#print axioms TargetLocalNoise.bounded_comp
#print axioms TargetLocalNoise.high
#print axioms TargetLocalNoise.coarse
