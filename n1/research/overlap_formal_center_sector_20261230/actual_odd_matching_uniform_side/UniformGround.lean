import UniformTrial

/-! The scalar magnetic clock in centered coordinates [-m,m).
The lower neighbor at -m wraps to m-1. Its Gaussian weight increases.
The upper neighbor at m-1 wraps to -m, preserving its weight. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open Real
namespace Actual1655.EvenFlux

def trialGauss (θ n : ℝ) := exp (-(trialWidth θ*θ*n^2/2))

def clockRow (θ : ℝ) (m : ℕ) (f : ℤ → ℝ) (n : ℤ) : ℝ :=
  (2 - cos (θ*n))*f n -
    (f (if n = -(m:ℤ) then (m:ℤ)-1 else n-1) +
     f (if n = (m:ℤ)-1 then -(m:ℤ) else n+1))/2

def clockWindow (m : ℕ) := Finset.Ico (-(m:ℤ)) (m:ℤ)

theorem trial_gauss_neighbors (θ n : ℝ) :
    (trialGauss θ (n-1) + trialGauss θ (n+1))/2 =
      trialRatio θ * cosh (trialWidth θ*(θ*n)) * trialGauss θ n := by
  rw [trialGauss,trialGauss,trialGauss,trialRatio,cosh_eq,
    ← mul_div_assoc,div_mul_eq_mul_div,mul_add,add_mul,
    ← exp_add,← exp_add,← exp_add,← exp_add]
  congr 3 <;> ring

theorem trial_gauss_wrap (θ : ℝ) (lo : 0 ≤ θ) (m : ℕ) (n : ℤ) :
    trialGauss θ (n-1) + trialGauss θ (n+1) ≤
      trialGauss θ (↑(if n = -(m:ℤ) then (m:ℤ)-1 else n-1):ℝ) +
      trialGauss θ (↑(if n = (m:ℤ)-1 then -(m:ℤ) else n+1):ℝ) := by
  apply add_le_add
  · split
    · rename_i h
      subst n
      push_cast
      rw [trialGauss,trialGauss,exp_le_exp]
      have pos : 0 ≤ trialWidth θ*θ := by unfold trialWidth; positivity
      have work : ((m:ℝ)-1)^2 ≤ (-(m:ℝ)-1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
      linarith only [mul_le_mul_of_nonneg_left work pos]
    · push_cast; exact le_rfl
  · split
    · rename_i h
      subst n
      push_cast
      rw [trialGauss,trialGauss,sub_add_cancel,neg_sq]
    · push_cast; exact le_rfl

theorem trial_clock_row (θ : ℝ) (lo : 0 ≤ θ) (hi : θ ≤ 2/125) (m : ℕ) (n : ℤ) :
    clockRow θ m (fun k => trialGauss θ k) n ≤
    (θ/2 - θ^2/64)*trialGauss θ n := by
  have a := trial_gauss_wrap θ lo m n
  have b := mul_le_mul_of_nonneg_right (trial_symbol θ (θ*n) lo hi)
    (show 0 ≤ trialGauss θ n from (exp_pos _).le)
  rw [sub_mul,← trial_gauss_neighbors] at b
  unfold clockRow
  linarith only [a,b]

theorem trial_clock_upper (θ : ℝ) (lo : 0 ≤ θ) (hi : θ ≤ 2/125)
    (m : ℕ) (hm : 0 < m) (μ : ℝ)
    (rayleigh : ∀ f : ℤ → ℝ, μ * (∑ n ∈ clockWindow m, (f n)^2) ≤
      ∑ n ∈ clockWindow m, f n * clockRow θ m f n) :
    μ ≤ θ/2 - θ^2/64 := by
  let f := fun n : ℤ => trialGauss θ n
  have pos : 0 < ∑ n ∈ clockWindow m, (f n)^2 := by
    apply Finset.sum_pos (fun n _ => pow_pos (exp_pos _) _)
    exact ⟨0,Finset.mem_Ico.mpr (by omega)⟩
  apply le_of_mul_le_mul_right _ pos
  refine (rayleigh f).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have h := mul_le_mul_of_nonneg_left (trial_clock_row θ lo hi m n)
    (show 0 ≤ f n from (exp_pos _).le)
  dsimp [f] at *
  linarith only [h]

#print axioms trial_gauss_neighbors
#print axioms trial_gauss_wrap
#print axioms trial_clock_row
#print axioms trial_clock_upper
end Actual1655.EvenFlux
