import ChargeLimit.ScalarQuadratic

/-! An oriented fourth root of a product of the physical quadratics
inherits the boundary estimate, with no assumption on multiplicities. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

theorem unit : Divisors 1 := by
  intro p hd he
  obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp
    (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd))
  rw [eval_C] at he
  exact balanced_const he.le

theorem Extend.divisors (hg : Extend g) : Divisors g := by
  simpa only [mul_one] using hg 1 unit

theorem divisor {ι : Type} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (he : 0 < p.eval 1)
    (h : p^4 = ∏ i, quad (f i)) : Balanced p := by
  have u : Extend (∏ i, quad (f i)) :=
    Finset.prod_induction _ Extend (fun _ _ a b => a.mul b) extend_one
      (fun i _ => quadratic (hf i))
  apply u.divisors p _ he
  rw [← h]
  exact dvd_pow_self _ (by decide)

end ChargeLimit.ScalarMass
