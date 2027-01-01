import LevelFlow.Uniform

/-! Use R equal to the square root of L. The same estimate sees the actual combined order of each output. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {T : Tests X V} {B : Family V X} {s : ℕ}
variable {b : ℕ → ℂ} {H : ∀ n, Module.End ℂ (V n)} {ε C : ℝ}
variable {ι : Type} [Fintype ι] {d : ℕ}

theorem units_norm {R : ℝ} (w : 1 ≤ R)
    (v : ∀ n, 0 < n → n ≤ d → ‖b n‖ ≤ R ^ n) {z : ℂ} (t : ‖z‖ ≤ R ^ 2)
    (x : Rows V ι d) (i : Index ι d) :
    ‖units b z ι d x i‖ ≤ R ^ total i * ‖x i‖ := by
  have f : 0 ≤ R := zero_le_one.trans w
  rw [units_at,norm_smul,norm_mul,norm_pow,total,pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (v _ (pos i) (small i)) (pow_le_pow_left₀ (norm_nonneg _) t _)
      (by positivity) (by positivity)) (norm_nonneg _)

theorem Five.profile (p : Five T B b H ε s) (r : Reference H C s)
    (c : 0 ≤ C) (k : C * (ceiling ι d * ε) ≤ 1/2)
    (u : ∀ n, 0 < n → n ≤ d → b n ≠ 0)
    {R : ℝ} (w : 1 ≤ R) (v : ∀ n, 0 < n → n ≤ d → ‖b n‖ ≤ R ^ n)
    {z : ℂ} (y : z ≠ 0) (t : ‖z⁻¹‖ ≤ R ^ 2)
    (h : T.works B s) (a : d ≤ s) (x : Rows V ι d) (i : Index ι d) :
    ‖forward T B h a z ι x i‖ ≤ R ^ total i * (2 * C * ‖x‖) := by
  have f : 0 ≤ R := zero_le_one.trans w
  rw [left_factor T B h a y b u]
  exact (units_norm w v t _ i).trans (mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm _ i).trans (p.inverse r c k u h a x)) (by positivity))

theorem Five.cost (p : Five T B b H ε s) (r : Reference H C s)
    (c : 0 ≤ C) (k : C * (ceiling ι d * ε) ≤ 1/2)
    (u : ∀ n, 0 < n → n ≤ d → b n ≠ 0)
    {R : ℝ} (w : 1 ≤ R) (v : ∀ n, 0 < n → n ≤ d → ‖b n‖ ≤ R ^ n)
    {z : ℂ} (y : z ≠ 0) (t : ‖z⁻¹‖ ≤ R ^ 2)
    (h : T.works B s) (a : d ≤ s) (x : Rows V ι d) :
    ‖forward T B h a z ι x‖ ≤ R ^ d * (2 * C * ‖x‖) := by
  have f : 0 ≤ R := zero_le_one.trans w
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact (p.profile r c k u w v y t h a x i).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w (bound i)) (by positivity))

end LevelFlow

#print axioms LevelFlow.units_norm
#print axioms LevelFlow.Five.profile
#print axioms LevelFlow.Five.cost
