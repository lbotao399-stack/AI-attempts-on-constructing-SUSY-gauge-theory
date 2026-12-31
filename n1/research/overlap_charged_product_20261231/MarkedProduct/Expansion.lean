import MarkedProduct.Abel
import MarkedProduct.Couplings

/-! Finite form of OA (4). Only the endpoints of the local term enter the accumulated error. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

def chargeCost (lam : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ j ∈ Finset.range q, Real.log (lam j)

def remainder (β lam u P : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.log (lam j) - (P (j+1) - P j + u j / β (j+1))

theorem expansion (β lam u P : ℕ → ℝ) (q : ℕ) :
    chargeCost lam q = (P q - P 0) +
      (∑ j ∈ Finset.range q, u j * (β (j+1))⁻¹) +
      ∑ j ∈ Finset.range q, remainder β lam u P j := by
  simp only [chargeCost, remainder, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    div_eq_mul_inv]
  have e := telescope P q
  rw [Finset.sum_sub_distrib] at e
  rw [e]
  ring

structure Loop (β lam : ℕ → ℝ) (L κ C E : ℝ) (q : ℕ) : Prop where
  near : ∃ (J : ℕ → ℝ → ℝ) (u P : ℕ → ℝ),
    Difference J u L q ∧
    (∀ j ≤ q, ∀ᶠ d in 𝓝[>] (0:ℝ), |J j d - κ * Real.log (1/d)| ≤ C) ∧
    |P q - P 0| ≤ 2*C ∧
    ∑ j ∈ Finset.range q, |remainder β lam u P j| ≤ E

def loss (a D C E : ℝ) : ℝ := 2*C + 2*C * (a⁻¹ + D/a^2) + E

variable {β lam : ℕ → ℝ} {a A D L κ C E : ℝ} {q : ℕ}

theorem loop_error (l : 0 < L) (c : 0 ≤ C)
    (w : Track β a A D q) (z : Loop β lam L κ C E q) :
    |chargeCost lam q - κ * Real.log L * ∑ j ∈ Finset.range q, (β (j+1))⁻¹| ≤
      loss a D C E := by
  obtain ⟨J,u,P,t,p,b,h⟩ := z.near
  have r := (weighted_center l t p (fun j => (β j)⁻¹)).trans
    (mul_le_mul_of_nonneg_left (variation w) (by positivity))
  have g := (Finset.abs_sum_le_sum_abs _ _).trans h
  rw [expansion β lam u P q, abs_le, loss]
  rcases abs_le.mp b with ⟨b₁,b₂⟩
  rcases abs_le.mp r with ⟨r₁,r₂⟩
  rcases abs_le.mp g with ⟨g₁,g₂⟩
  constructor <;> linarith only [b₁,b₂,r₁,r₂,g₁,g₂]

theorem growth (l : 1 < L) (k : 0 < κ) (c : 0 ≤ C)
    (w : Track β a A D q) (z : Loop β lam L κ C E q) :
    (κ * Real.log L * A⁻¹) * Real.log (len q) -
      (loss a D C E + κ * Real.log L * A⁻¹) ≤ chargeCost lam q ∧
    chargeCost lam q ≤ (κ * Real.log L * a⁻¹) * Real.log (len q) + loss a D C E := by
  obtain ⟨p,r⟩ := abs_le.mp (loop_error (zero_lt_one.trans l) c w z)
  have t := (mul_pos k (Real.log_pos l)).le
  obtain ⟨b,d⟩ := weight_sum w
  exact ⟨by linarith only [p, mul_le_mul_of_nonneg_left b t],
    by linarith only [r, mul_le_mul_of_nonneg_left d t]⟩

end MarkedProduct

#print axioms MarkedProduct.expansion
#print axioms MarkedProduct.loop_error
#print axioms MarkedProduct.growth
