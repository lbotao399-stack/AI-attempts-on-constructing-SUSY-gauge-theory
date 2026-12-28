import TraceLimit
import Mathlib.Analysis.Complex.Liouville

/-!
# One fixed complex disk gives all the required derivatives

The radius and the order of growth are independent of the small
separation. The constants of differentiation may depend on the order.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {R r : ℝ} {F : ℂ → ℂ}

theorem disk_iterates (h : DifferentiableOn ℂ F (ball 0 R)) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n F) (ball 0 R) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_ball

theorem disk_bound (n : ℕ) (h : r < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : ℂ → ℂ) (B : ℝ), DifferentiableOn ℂ G (ball 0 R) →
      (∀ z ∈ ball (0:ℂ) R, ‖G z‖ ≤ B) →
      ∀ z ∈ ball (0:ℂ) r, ‖iteratedDeriv n G z‖ ≤ C*B := by
  induction n generalizing r with
  | zero =>
    refine ⟨1,one_pos,fun G B _ a z hz => ?_⟩
    simpa only [one_mul,iteratedDeriv_zero] using a z (ball_subset_ball h.le hz)
  | succ n ih =>
    let s := (R-r)/3
    have hs : 0 < s := by unfold s; linarith
    obtain ⟨C,hc,k⟩ := ih (r := r+s) (by unfold s; linarith)
    refine ⟨C/s,div_pos hc hs,fun G B d a z hz => ?_⟩
    have incl : closedBall z s ⊆ ball (0:ℂ) (r+s) := by
      intro y hy
      rw [mem_ball]
      rw [mem_closedBall] at hy
      rw [mem_ball] at hz
      exact (dist_triangle y z 0).trans_lt (by linarith)
    have sm : closure (ball z s) ⊆ ball (0:ℂ) R :=
      closure_ball_subset_closedBall.trans (incl.trans (ball_subset_ball (by unfold s; linarith)))
    have c := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs
      ((disk_iterates d n).mono sm).diffContOnCl
      (fun y hy => k G B d a y (incl (sphere_subset_closedBall hy)))
    rw [iteratedDeriv_succ,div_mul_eq_mul_div]
    exact c

theorem disk_jet (n : ℕ) (hr : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : ℂ → ℂ) (B ρ : ℝ), (n:ℝ)*ρ < R/2 →
    DifferentiableOn ℂ G (ball 0 R) → (∀ z ∈ ball (0:ℂ) R, ‖G z‖ ≤ B) →
    forward_jet (fun i x => iteratedDeriv i G x) n ρ (C*B) := by
  obtain ⟨C,hc,k⟩ := disk_bound n (half_lt_self hr)
  refine ⟨C,hc,fun G B ρ hs d a => ?_⟩
  have incl (u : ℝ) (hu : u ∈ Icc (0:ℝ) (n*ρ)) : (u : ℂ) ∈ ball (0:ℂ) (R/2) := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hu.1]
    exact lt_of_le_of_lt hu.2 hs
  refine ⟨?_, fun u hu => k G B d a _ (incl u hu)⟩
  intro i _ x hx
  have v := ball_subset_ball (half_lt_self hr).le (incl x hx)
  have e := ((disk_iterates d i).differentiableAt (isOpen_ball.mem_nhds v)).hasDerivAt
  simp only [iteratedDeriv_succ]
  exact e.comp_ofReal.hasDerivWithinAt

#print axioms XuGap.EnergyUnits.disk_iterates
#print axioms XuGap.EnergyUnits.disk_bound
#print axioms XuGap.EnergyUnits.disk_jet

end EnergyUnits
end XuGap
