import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Original (10.25) ordered actual exponent term, whose value and each
ordered exponent jet have genuine sqrt-residual price s²P. Every scalar
exponential derivative term retains one s after arbitrary finite Bell
product. Numerical path source of these exponent jets is separate. -/
noncomputable section
open scoped BigOperators
namespace XuGap

theorem originalSelectedRatioValueEnvelope851 (L : ℂ) (s P : ℝ)
    (hs : 0≤s) (hs1 : s≤1) (hP : 0≤P) (hL : ‖L‖≤s^2*P) :
    ‖Complex.exp L-1‖≤s*Real.exp (2*s*P) := by
  let u:=s*P
  have hu : 0≤u := mul_nonneg hs hP
  have hmul : s*u≤u := by simpa using mul_le_mul_of_nonneg_right hs1 hu
  have hL' : ‖L‖≤s*u := by dsimp [u]; nlinarith only [hL]
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp L 1
  have h₁ : ‖Complex.exp L-1‖≤‖L‖*Real.exp ‖L‖ := by simpa using h
  have huE : u≤Real.exp u := by simpa using Real.pow_div_factorial_le_exp u hu 1
  calc
    _ ≤ ‖L‖*Real.exp ‖L‖ := h₁
    _ ≤ (s*u)*Real.exp u := mul_le_mul hL' (Real.exp_le_exp.mpr (hL'.trans hmul)) (Real.exp_nonneg _) (mul_nonneg hs hu)
    _ ≤ s*(Real.exp u*Real.exp u) := by rw [mul_assoc]; gcongr
    _ = _ := by rw [show 2*s*P=u+u by dsimp [u]; ring,Real.exp_add] 

/-- One exact positive-order exponential derivative Bell term with k≥1
nonempty blocks. No derivative of hard predicates is involved. -/
theorem originalSelectedRatioBellTermEnvelope851 (L : ℂ) (s P : ℝ)
    (hs : 0≤s) (hs1 : s≤1) (hP : 0≤P) (hL : ‖L‖≤s^2*P)
    (k : ℕ) (hpos : 0<k) (D : Fin k→ℂ) (hD : ∀ i,‖D i‖≤s^2*P) :
    ‖Complex.exp L*(∏ i,D i)‖≤((k.factorial:ℝ)*s)*Real.exp (2*s*P) := by
  let u:=s*P
  have hu : 0≤u := mul_nonneg hs hP
  have hmul : s*u≤u := by simpa using mul_le_mul_of_nonneg_right hs1 hu
  have hL' : ‖L‖≤s*u := by dsimp [u]; nlinarith only [hL]
  have hDu : ∀ i,‖D i‖≤s*u := by intro i; dsimp [u]; nlinarith only [hD i]
  have hprod : ‖∏ i,D i‖≤(s*u)^k := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : Fin k,s*u := Finset.prod_le_prod (fun i _=>norm_nonneg (D i)) (fun i _=>hDu i)
      _ = _ := by simp
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hsPow : s^(j+1)≤s := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hs hs1) hs
  have hfact : 0 < (((j+1).factorial):ℝ) := by exact_mod_cast Nat.factorial_pos (j+1)
  have huPow : u^(j+1)≤((j+1).factorial:ℝ)*Real.exp u := by
    have h:=Real.pow_div_factorial_le_exp u hu (j+1)
    apply (div_le_iff₀ hfact).mp at h
    simpa [mul_comm] using h
  calc
    _ ≤ Real.exp u * ((s*u)^(j+1)) := by
      rw [norm_mul]
      exact mul_le_mul ((Complex.norm_exp_le_exp_norm L).trans (Real.exp_le_exp.mpr (hL'.trans hmul))) hprod (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ Real.exp u * (s*(((j+1).factorial:ℝ)*Real.exp u)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [mul_pow]
      exact mul_le_mul hsPow huPow (by positivity) hs
    _ = _ := by rw [show 2*s*P=u+u by dsimp [u]; ring,Real.exp_add]; ring

#print axioms originalSelectedRatioValueEnvelope851
#print axioms originalSelectedRatioBellTermEnvelope851
end XuGap
