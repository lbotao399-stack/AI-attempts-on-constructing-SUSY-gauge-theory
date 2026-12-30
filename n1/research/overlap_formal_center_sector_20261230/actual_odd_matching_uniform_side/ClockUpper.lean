import HarperClock
import UniformGround

/-! Upper bound for the least spectral value of the actual clock matrix. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM.CF Real
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux.Harper

variable {n : ℕ} {θ : ℝ}

def centered (x : ℝ) := if x ≤ π then x else x - 2*π

theorem centered_sq (x : ℝ) :
    (centered x)^2 ≤ x^2 ∧ (centered x)^2 ≤ (x-2*π)^2 := by
  unfold centered
  split <;> constructor <;> nlinarith [pi_pos]

theorem centered_cos (x : ℝ) : cos (centered x) = cos x := by
  unfold centered
  split
  · rfl
  exact cos_sub_two_pi _

theorem centered_next (per : (n+1:ℝ)*θ = 2*π) (i : Fin (n+1)) :
    (centered (pt θ (i+1)))^2 ≤ (centered (pt θ i)+θ)^2 := by
  rcases successor per i with a|⟨a,_⟩
  · rw [a]
    by_cases e : pt θ i ≤ π
    · rw [show centered (pt θ i) = pt θ i from if_pos e]
      exact (centered_sq _).1
    rw [show centered (pt θ i) = pt θ i - 2*π from if_neg e,
      sub_add_eq_add_sub]
    exact (centered_sq _).2
  rw [a,show centered 0 = 0 from if_pos pi_pos.le,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

theorem centered_prev (per : (n+1:ℝ)*θ = 2*π) (i : Fin (n+1)) :
    (centered (pt θ (i-1)))^2 ≤ (centered (pt θ i)-θ)^2 := by
  rcases predecessor per i with a|⟨a,b⟩
  · rw [a]
    by_cases e : pt θ i ≤ π
    · rw [show centered (pt θ i) = pt θ i from if_pos e]
      exact (centered_sq _).1
    rw [show centered (pt θ i) = pt θ i - 2*π from if_neg e,
      sub_right_comm (pt θ i)]
    exact (centered_sq _).2
  rw [a,b,show centered 0 = 0 from if_pos pi_pos.le]
  exact (centered_sq _).2.trans_eq (by ring)

def seed (θ : ℝ) (i : Fin (n+1)) := trialGauss θ (centered (pt θ i)/θ)

theorem seed_mono (hp : 0 < θ) (x y : ℝ) (h : x^2 ≤ y^2) :
    trialGauss θ (y/θ) ≤ trialGauss θ (x/θ) := by
  rw [trialGauss,trialGauss,exp_le_exp,div_pow,div_pow]
  have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (sq_nonneg θ))
    (show 0 ≤ trialWidth θ * θ by unfold trialWidth; positivity)
  linarith only [hh]

theorem seed_row (hp : 0 < θ) (hu : θ ≤ 16/1000) (per : (n+1:ℝ)*θ = 2*π)
    (i : Fin (n+1)) :
    (2-cos (pt θ i)-(θ/2-θ^2/64))*seed θ i ≤ (seed θ (i+1)+seed θ (i-1))/2 := by
  let x := centered (pt θ i)
  have a := seed_mono hp _ _ (centered_next per i)
  have b := seed_mono hp _ _ (centered_prev per i)
  rw [add_div,div_self hp.ne'] at a
  rw [sub_div,div_self hp.ne'] at b
  have h := mul_le_mul_of_nonneg_right (trial_symbol θ x hp.le (by linarith))
    (show 0 ≤ seed θ i from (exp_pos _).le)
  have e := trial_gauss_neighbors θ (x/θ)
  rw [mul_div_cancel₀ _ hp.ne'] at e
  dsimp only [x,seed] at e h ⊢
  rw [centered_cos] at h
  linarith only [a,b,e,h]

theorem seed_bound (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000) (per : (n+1:ℝ)*θ = 2*π) :
    let u := fun i : Fin (n+1) => (seed θ i:ℂ)
    (star u ⬝ᵥ operator n θ *ᵥ u).re ≤ (θ/2-θ^2/64) * (star u ⬝ᵥ u).re := by
  let f := fun i : Fin (n+1) => seed θ i
  let r : Equiv.Perm (Fin (n+1)) := Equiv.addRight 1
  have eq := Equiv.sum_comp r (fun i => f (i-1)*f i)
  change (∑ i, f (i+1-1)*f (i+1)) = _ at eq
  simp only [add_sub_cancel_right] at eq
  have h (i : Fin (n+1)) :
      2*(f i)^2 - cos (pt θ i)*(f i)^2 - (θ/2-θ^2/64)*(f i)^2 ≤
        (1/2)*(f i*f (i+1) + f (i-1)*f i) := by
    have p := mul_le_mul_of_nonneg_right (seed_row hp hu per i)
      (show 0 ≤ seed θ i from (exp_pos _).le)
    unfold f
    linarith only [p]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,Finset.sum_add_distrib,← eq] at sum
  dsimp only
  rw [operator,plane_form,clock_form,shift_form,vector_size]
  simp only [phase_re,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.star_def,
    Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [show (∑ i, f i * f (i+1)) = ∑ i, f (i+1) * f i from
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)] at sum
  unfold f at sum
  linarith only [sum]

theorem clock_upper (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000) (per : (n+1:ℝ)*θ = 2*π)
    (μ : ℝ) (lower : μ • (1:Op (Fin (n+1))) ≤ operator n θ) : μ ≤ θ/2-θ^2/64 := by
  let u := fun i : Fin (n+1) => (seed θ i:ℂ)
  have p : 0 < (star u ⬝ᵥ u).re := by
    rw [vector_size]
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    rw [show u i = (seed θ i:ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < seed θ i from exp_pos _)]
    exact pow_pos (exp_pos _) _
  have h := tested_mono lower u
  rw [tested_smul,tested_one] at h
  exact le_of_mul_le_mul_right (h.trans (seed_bound θ hp hu per)) p

#print axioms centered_sq
#print axioms centered_cos
#print axioms centered_next
#print axioms centered_prev
#print axioms seed_mono
#print axioms seed_row
#print axioms seed_bound
#print axioms clock_upper
end Actual1655.EvenFlux.Harper
