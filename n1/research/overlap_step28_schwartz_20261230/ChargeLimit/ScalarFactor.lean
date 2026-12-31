import ChargeLimit.ScalarStage

/-! A prime multiplier can be removed from the divisor or its cofactor.
Iteration passes the boundary estimate from the determinant to the Pfaffian. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

theorem Balanced.attach (hp : Balanced p) (hg : Positive g) (hd : g.natDegree ≤ 2) :
    Balanced (g*p) := by
  apply Stage.close _ hp.pos
  have e := g.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
  rw [e,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  exact ((Stage.monomial hp (hg 0) (by decide)).add
    (Stage.monomial hp (hg 1) (by decide))).add (Stage.monomial hp (hg 2) le_rfl)

def Divisors (g : ℝ[X]) := ∀ p, p ∣ g → 0 < p.eval 1 → Balanced p

def Extend (g : ℝ[X]) := ∀ h, Divisors h → Divisors (g*h)

theorem Extend.prime (ha : Prime g) (hg : Positive g) (hd : g.natDegree ≤ 2)
    (hv : 0 < g.eval 1) : Extend g := by
  rintro h hh p ⟨b,hb⟩ hp
  rcases ha.dvd_or_dvd (show g ∣ p*b from ⟨h,hb.symm⟩) with h₁|h₂
  · obtain ⟨m,rfl⟩ := h₁
    rw [mul_assoc] at hb
    have hm := mul_left_cancel₀ ha.ne_zero hb
    rw [eval_mul] at hp
    exact (hh m ⟨b,hm⟩ (pos_of_mul_pos_right hp hv.le)).attach hg hd
  obtain ⟨m,rfl⟩ := h₂
  rw [mul_left_comm p] at hb
  exact hh p ⟨m,mul_left_cancel₀ ha.ne_zero hb⟩ hp

theorem Extend.mul (a : Extend g) (b : Extend h) : Extend (g*h) := by
  intro p hp
  rw [mul_assoc]
  exact a _ (b p hp)

theorem extend_one : Extend 1 := by
  intro p hp
  rwa [one_mul]

end ChargeLimit.ScalarMass
