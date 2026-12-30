import RoughHarmonic.Budget
import RoughHarmonic.Torus

/-!
# Counting the same sites on every family of parallel lines
-/
namespace RoughHarmonic
noncomputable section
variable {n : ℕ}

abbrev Grid (n : ℕ) := Axis n × Axis n × Axis n × Axis n
abbrev Transverse (n : ℕ) := Axis n × Axis n × Axis n

/-- Move the last slot to one of the four successive positions. -/
def firstAxis (n : ℕ) : Equiv.Perm (Grid n) := Equiv.refl _

def secondAxis (n : ℕ) : Equiv.Perm (Grid n) where
  toFun | (w,z,x,y) => (w,z,y,x)
  invFun | (w,z,y,x) => (w,z,x,y)
  left_inv _ := rfl
  right_inv _ := rfl

def thirdAxis (n : ℕ) : Equiv.Perm (Grid n) where
  toFun | (w,y,x,z) => (w,z,y,x)
  invFun | (w,z,y,x) => (w,y,x,z)
  left_inv _ := rfl
  right_inv _ := rfl

def fourthAxis (n : ℕ) : Equiv.Perm (Grid n) where
  toFun | (z,y,x,w) => (w,z,y,x)
  invFun | (w,z,y,x) => (z,y,x,w)
  left_inv _ := rfl
  right_inv _ := rfl

def parallel (e : Equiv.Perm (Grid n)) (v : Grid n → ℝ)
    (t : Transverse n) (i : Axis n) : ℝ :=
  v (e (t.1,t.2.1,t.2.2,i))

def edgeCost (σ : Equiv.Perm (Axis n)) (v : Grid n → ℝ)
    (e : Equiv.Perm (Grid n)) : ℝ :=
  Real.sqrt (∑ t, ∑ i, (parallel e v t (σ i) - parallel e v t i) ^ 2)

def lineTotal (σ : Equiv.Perm (Axis n)) (v : Grid n → ℝ)
    (e : Equiv.Perm (Grid n)) : ℝ :=
  ∑ t, lineBudget σ (parallel e v t)

theorem parallel_power (e : Equiv.Perm (Grid n)) (v : Grid n → ℝ) (k : ℕ) :
    (∑ t, ∑ i, parallel e v t i ^ k) = ∑ x, v x ^ k := by
  have h := Equiv.sum_comp e (fun x => v x ^ k)
  simp only [Grid, Transverse, parallel, Fintype.sum_prod_type] at h ⊢
  exact h

theorem line_total_bound (σ : Equiv.Perm (Axis n)) (v : Grid n → ℝ)
    (e : Equiv.Perm (Grid n)) (g : ℝ) (hg : edgeCost σ v e ≤ g) :
    lineTotal σ v e ≤ Real.sqrt (∑ x, v x ^ 4) *
      (Real.sqrt (∑ x, v x ^ 2) / (n+1 : ℝ) + 3*g) := by
  have h := budget_sum σ (parallel e v)
  rw [parallel_power e v 4, parallel_power e v 2] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left hg (by norm_num)

theorem grid_cubes (σ : Equiv.Perm (Axis n)) (hσ : Forward σ)
    (v : Grid n → ℝ) (hv : ∀ x, 0 ≤ v x) :
    (∑ x, v x ^ 4)^3 ≤
      lineTotal σ v (firstAxis n) * lineTotal σ v (secondAxis n) *
      lineTotal σ v (thirdAxis n) * lineTotal σ v (fourthAxis n) := by
  let a := fun y z w => lineBudget σ (parallel (firstAxis n) v (w,z,y))
  let b := fun x z w => lineBudget σ (parallel (secondAxis n) v (w,z,x))
  let c := fun x y w => lineBudget σ (parallel (thirdAxis n) v (w,y,x))
  let d := fun x y z => lineBudget σ (parallel (fourthAxis n) v (z,y,x))
  have ha : ∀ y z w, 0 ≤ a y z w := fun _ _ _ => budget_nonneg _ _ (fun _ => hv _)
  have hb : ∀ x z w, 0 ≤ b x z w := fun _ _ _ => budget_nonneg _ _ (fun _ => hv _)
  have hc : ∀ x y w, 0 ≤ c x y w := fun _ _ _ => budget_nonneg _ _ (fun _ => hv _)
  have hd : ∀ x y z, 0 ≤ d x y z := fun _ _ _ => budget_nonneg _ _ (fun _ => hv _)
  have h (x y z w : Axis n) :
      (v (w,z,y,x) ^ 4)^3 ≤ a y z w * b x z w * c x y w * d x y z := by
    let u := v (w,z,y,x) ^ 3
    have hu : 0 ≤ u := pow_nonneg (hv _) _
    have h₁ : u ≤ a y z w := line_bound σ hσ (parallel (firstAxis n) v (w,z,y)) x
    have h₂ : u ≤ b x z w := line_bound σ hσ (parallel (secondAxis n) v (w,z,x)) y
    have h₃ : u ≤ c x y w := line_bound σ hσ (parallel (thirdAxis n) v (w,y,x)) z
    have h₄ : u ≤ d x y z := line_bound σ hσ (parallel (fourthAxis n) v (z,y,x)) w
    have h₁₂ := mul_le_mul h₁ h₂ hu (ha y z w)
    have h₁₂₃ := mul_le_mul h₁₂ h₃ hu (mul_nonneg (ha y z w) (hb x z w))
    calc
      _ = u * u * u * u := by unfold u; ring
      _ ≤ _ := mul_le_mul h₁₂₃ h₄ hu
        (mul_nonneg (mul_nonneg (ha y z w) (hb x z w)) (hc x y w))
  have hl := loomis_whitney (fun x y z w => v (w,z,y,x) ^ 4) a b c d
    (fun _ _ _ _ => by positivity) ha hb hc hd h
  simp only [lineTotal, Grid, Transverse, Fintype.sum_prod_type]
  exact hl

end
end RoughHarmonic

#print axioms RoughHarmonic.parallel_power
#print axioms RoughHarmonic.line_total_bound
#print axioms RoughHarmonic.grid_cubes
