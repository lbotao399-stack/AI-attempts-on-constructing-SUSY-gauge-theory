import TargetThinAnnihilator.Difference

/-! A finite error inequality for independently reduced slots on the common lattice. All the probes on the right use the undisturbed Gaussian. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
variable {α : Type*} (t : α → ℕ) (x : α → Lattice N)
    (F : α → Observable N) (w : List α) (L R : Observable N)
theorem joint_error (hc : IsCutoff c) {r : ℕ} (hr : 0 < r)
    (hw : w.Pairwise (clearance t x r)) (hs : clearWord t x F w L R β c)
    (hF : ∀ a ∈ w, Tame (F a)) (hL : Tame L) (hR : Tame R)
    {B : ℕ → ℝ}
    (hv : ∀ k, 1 ≤ k → 2*k ≤ (marked t x w).card → ∀ l, orders (marked t x w) k l →
      variation β c (fun U => word l * originalProduct F w L R U) ≤ B k) :
    ‖latticeIntegral β c (reducedProduct t x F w L R) -
      latticeIntegral β c (originalProduct F w L R)‖ ≤
    allowance (marked t x w).card (penalty r) B := by
  have ha := tame_original F w L R hF hL hR
  have h₁ := density_integrable hc β (tame_reduced t x F w L R hF hL hR)
  have h₂ := density_integrable hc β ha
  have eq : (fun U => physical β c (originalProduct F w L R) U
      (gaussianOn (defect t x w U)) - physical β c (originalProduct F w L R) U 1) =
      fun U => density β c (reducedProduct t x F w L R) U -
        density β c (originalProduct F w L R) U := by
    funext U
    rw [replacement_at t x F w L R hs, physical_one]
  have h := perturbation (μ := gaugeMeasure (N*2)) (B := B)
    (physical β c (originalProduct F w L R)) (defect t x w)
    (marked t x w) (penalty_nonneg r) (initial_edges t x w hr hw)
    (fun U hn => defect_bound t x hc hr hw U (physical_support _ U hn))
    (by rw [eq]; exact h₁.sub h₂)
    (fun k hk hm l hl =>
      ⟨(density_integrable hc β ((tame_const (word l)).mul ha)).norm, hv k hk hm l hl⟩)
  rw [eq, integral_sub h₁ h₂] at h
  exact h

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.joint_error
