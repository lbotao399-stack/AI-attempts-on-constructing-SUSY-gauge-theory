import TargetThinPolynomials.Framed

/-! Subexponential magnitudes along a fixed cutoff sequence. No uniformity in the period or in the choice of a test is imposed. -/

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
def slow (z : ℕ → ℝ) (a : ℕ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ‖a n‖ ≤ Real.exp (ε * z n)

theorem exp_eventually (hz : Tendsto z atTop atTop) {ε : ℝ} (he : 0 < ε) (C : ℝ) :
    ∀ᶠ n in atTop, C ≤ Real.exp (ε * z n) :=
  (Real.tendsto_exp_atTop.comp (hz.const_mul_atTop he)).eventually (eventually_ge_atTop C)

theorem slow.const (hz : Tendsto z atTop atTop) (c : E) : slow z (fun _ => c) :=
  fun _ he => exp_eventually hz he ‖c‖

theorem slow.norm (ha : slow z a) : slow z (fun n => ‖a n‖) :=
  fun ε he => by simpa using ha ε he

theorem slow.add (ha : slow z a) (hb : slow z b) (hz : Tendsto z atTop atTop) :
    slow z (fun n => a n + b n) := by
  intro ε he
  have h := half_pos he
  filter_upwards [ha _ h, hb _ h, exp_eventually hz h 2] with n h₁ h₂ h₃
  calc
    _ ≤ _ := norm_add_le (a n) (b n)
    _ ≤ 2 * Real.exp (ε / 2 * z n) := by linarith
    _ ≤ Real.exp (ε / 2 * z n) * Real.exp (ε / 2 * z n) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem slow.mul {R : Type*} [NormedRing R] {u v : ℕ → R}
    (hu : slow z u) (hv : slow z v) : slow z (fun n => u n * v n) := by
  intro ε he
  filter_upwards [hu _ (half_pos he), hv _ (half_pos he)] with n h₁ h₂
  refine (norm_mul_le _ _).trans ((mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans ?_)
  rw [← Real.exp_add, show ε / 2 * z n + ε / 2 * z n = ε * z n by ring]

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.slow
#print axioms TargetThinPolynomials.exp_eventually
#print axioms TargetThinPolynomials.slow.const
#print axioms TargetThinPolynomials.slow.norm
#print axioms TargetThinPolynomials.slow.add
#print axioms TargetThinPolynomials.slow.mul
