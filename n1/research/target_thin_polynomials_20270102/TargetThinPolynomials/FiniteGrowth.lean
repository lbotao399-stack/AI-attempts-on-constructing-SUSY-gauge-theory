import TargetThinPolynomials.Slow
import TargetThinAnnihilator.Uniform

/-! Only fixed finite sums and products occur in the local frame and the output word. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
open Filter Topology
variable {z : ℕ → ℝ} {E : Type*} [NormedAddCommGroup E] {a b : ℕ → E}
theorem slow.sum {ι : Type*} (hz : Tendsto z atTop atTop)
    (s : Finset ι) (a : ι → ℕ → E) (h : ∀ i, slow z (a i)) :
    slow z (fun n => ∑ i ∈ s, a i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact slow.const hz 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih hz

theorem slow.pow {u : ℕ → ℝ} (h : slow z u) (hz : Tendsto z atTop atTop) (k : ℕ) :
    slow z (fun n => u n ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact slow.const hz 1
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul h

theorem slow.real_pow (hz : Tendsto z atTop atTop) (a : ℝ) :
    slow z (fun n => z n ^ a) := by
  intro ε he
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a ε he).comp hz
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),
    hz.eventually (eventually_ge_atTop 0)] with n hn hp
  change z n ^ a * Real.exp (-ε * z n) < 1 at hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp a),
    ← div_le_one (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
  exact hn.le

theorem slow.bound {u v : ℕ → ℝ} (h : slow z v)
    (hu : ∀ᶠ n in atTop, 0 ≤ u n ∧ u n ≤ v n) : slow z u := by
  intro ε he
  filter_upwards [h ε he, hu] with n hv h'
  rw [Real.norm_eq_abs, abs_of_nonneg h'.1]
  exact h'.2.trans ((le_abs_self _).trans hv)

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.slow.sum
#print axioms TargetThinPolynomials.slow.pow
#print axioms TargetThinPolynomials.slow.real_pow
#print axioms TargetThinPolynomials.slow.bound
