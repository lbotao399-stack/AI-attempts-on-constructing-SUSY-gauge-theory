import ActualAnalyticCoefficientLite
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Taylor-coefficient producer on a fixed interior disk. A roster can
contain F, FP, F', FP', and b', so no convergence of b is required.
All five functions must be bounded on the same disk; F' and FP' obtain
this by the Cauchy derivative estimate on a smaller disk. -/
namespace ActualCauchyCoefficient432
open Filter Topology Set Metric
open ActualAnalyticCoefficientLite

noncomputable def coeff (f : ℂ → ℂ) (ρ : ℝ) (m : ℕ) : ℂ :=
  (ρ : ℂ)^m * ((m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0)

/-- Cauchy's actual derivative estimate supplies scaled coefficient
bounds, not an independently selected Taylor series. -/
theorem coeff_bound {f : ℂ → ℂ} {R ρ M : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hM : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M) (m : ℕ) :
    ‖coeff f ρ m‖ ≤ M := by
  have hball : closedBall (0:ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball hρR
  have hdc : DiffContOnCl ℂ f (ball 0 ρ) :=
    (hf.mono (closure_ball_subset_closedBall.trans hball)).diffContOnCl
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    m hρ hdc (fun z hz => hM z (hball (sphere_subset_closedBall hz)))
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hp : 0 < ρ^m := pow_pos hρ _
  simp only [coeff,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hρ,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ ρ^m * ((m.factorial:ℝ)⁻¹ * (m.factorial * M / ρ^m)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hfac.le)) hp.le
    _ = M := by field_simp [hρ.ne', hfac.ne'] <;> ring

/-- Physical value read from the same scaled coefficients. -/
theorem read_value {f : ℂ → ℂ} {R ρ : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball 0 R)) {z : ℂ}
    (hz : z ∈ ball 0 R) : power (coeff f ρ) (z/(ρ:ℂ)) = f z := by
  rw [← Complex.taylorSeries_eq_on_ball' hz hf]
  unfold power coeff
  apply tsum_congr
  intro m
  rw [sub_zero, div_pow]
  have hp : (ρ:ℂ)^m ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ.ne')
  field_simp [hp] <;> ring

/-- Derivative bounded on the smaller concentric disk by midpoint
Cauchy; use this to include F' and FP' in the same coefficient roster.
The ambient derivative function is complex analytic. -/
theorem derivative_small_disk {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hM : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M) :
    ∀ z ∈ ball 0 (R/2), ‖deriv f z‖ ≤ M/(R/4) := by
  intro z hz
  have hρ : 0 < R/4 := by positivity
  have sub : closedBall z (R/4) ⊆ ball 0 R := by
    intro w hw
    apply mem_ball.mpr
    have hw' := mem_closedBall.mp hw
    have hz' := mem_ball.mp hz
    calc
      dist w 0 ≤ dist w z + dist z 0 := dist_triangle _ _ _
      _ < R := by linarith
  have hdc : DiffContOnCl ℂ f (ball z (R/4)) :=
    (hf.mono (closure_ball_subset_closedBall.trans sub)).diffContOnCl
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdc
    (fun w hw => hM w (sub (sphere_subset_closedBall hw)))

/-- One common analytic value subsequence and continuous limits on a
closed interior subdisk. The family roster is countable. -/
theorem common_analytic_values {ι : Type*} [Countable ι]
    (f : ℕ → ι → ℂ → ℂ) (M : ι → ℝ) (R ρ q : ℝ)
    (hρ : 0 < ρ) (hρR : ρ < R) (hq0 : 0 ≤ q) (hq : q < 1)
    (hM0 : ∀ t, 0 ≤ M t)
    (hf : ∀ N t, DifferentiableOn ℂ (f N t) (ball 0 R))
    (hb : ∀ N t, ∀ z ∈ ball 0 R, ‖f N t z‖ ≤ M t) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ F : ι → ℂ → ℂ,
      (∀ t, ContinuousOn (F t) { z | ‖z/(ρ:ℂ)‖ ≤ q }) ∧
      ∀ t z, ‖z/(ρ:ℂ)‖ ≤ q →
        Tendsto (fun N => f (j N) t z) atTop (𝓝 (F t z)) := by
  let a : ℕ → (ι × ℕ) → ℂ := fun N tm => coeff (f N tm.1) ρ tm.2
  obtain ⟨b,j,hj,hb',hl⟩ := common_coefficients a (fun tm => M tm.1)
    (fun N tm => coeff_bound hρ hρR (hf N tm.1) (hb N tm.1) tm.2)
  let F : ι → ℂ → ℂ := fun t z => power (fun m => b (t,m)) (z/(ρ:ℂ))
  refine ⟨j,hj,F,?_,?_⟩
  · intro t
    exact (power_continuousOn (fun m => b (t,m)) (hM0 t) hq0 hq
      (fun m => hb' (t,m))).comp
      ((continuous_id.div_const (ρ:ℂ)).continuousOn) (fun z hz => hz)
  · intro t z hz
    have hzR : z ∈ ball (0:ℂ) R := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ] at hz
      rw [mem_ball,dist_zero_right]
      have hz' := (div_le_iff₀ hρ).mp hz
      nlinarith
    have ht := power_limit (fun N => coeff (f (j N) t) ρ) (fun m => b (t,m))
      (hM0 t) hq0 hq hz
      (fun N m => coeff_bound hρ hρR (hf (j N) t) (hb (j N) t) m)
      (fun m => hl (t,m))
    exact ht.congr fun N => read_value hρ (hf (j N) t) hzR

end ActualCauchyCoefficient432

#print axioms ActualCauchyCoefficient432.coeff_bound
#print axioms ActualCauchyCoefficient432.read_value
#print axioms ActualCauchyCoefficient432.derivative_small_disk
#print axioms ActualCauchyCoefficient432.common_analytic_values
