import SeedJets.LogPrice

/-! No nonempty-seed hypothesis. A total count linear in the seeds costs at most one reduced exponential, with zero charge on the empty roster. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget Filter Topology
variable {M x g₀ g r t c : ℝ} {β : ℂ} {p : Comparison}

theorem extensive {a : ℝ} (n : ℕ) (h : M ≤ Real.exp a) (ha : 1 ≤ a) :
    M*n ≤ Real.exp (a*n) := by
  by_cases hz : n = 0
  · simp [hz]
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have h' : (n:ℝ) ≤ Real.exp (a*((n:ℝ)-1)) :=
    calc
      _ = (n:ℝ)-1+1 := by ring
      _ ≤ _ := (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr
        (le_mul_of_one_le_left (by linarith) ha))
  refine (mul_le_mul h h' (by positivity) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,show a+a*((n:ℝ)-1)=a*n by ring]

theorem charge_all (p : Comparison) (hM : 0 ≤ M) (q j : ℕ) (hc : 0 < c) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      ∀ n : ℕ, price 4 j r * n * (M*(1/g)^q) ≤ Real.exp (β.re*c*t^2/2*n) := by
  filter_upwards [logs.eventually (eventually_ge_atTop 1),auxiliary p 1 hc,
    powers p (show 0 ≤ j*((4:ℕ):ℝ)*2001^4*M by positivity) 8 q hc] with g₀ hx hu hp
  intro g r t β b n
  have hg := b.coupling
  have h := hu b
  rw [one_mul] at h
  have he := extensive n (hp b) ((one_le_pow₀ hx).trans h)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (price_poly 4 j hx b.radius b.r_hi) (Nat.cast_nonneg n)) (by positivity)).trans ?_
  exact (le_of_eq (by ring)).trans he

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.extensive
#print axioms XuGap.SeedJets.charge_all
