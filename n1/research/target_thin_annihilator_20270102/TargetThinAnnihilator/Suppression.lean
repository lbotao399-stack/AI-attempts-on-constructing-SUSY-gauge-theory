import TargetThinAnnihilator.JointPrice
import TargetThinAnnihilator.Exponential

/-! An explicit competition between separation, support population and integrated extra letters at the original vacuum. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
variable {α : Type*} (t : α → ℕ) (x : α → Lattice N)
    (F : α → Observable N) (w : List α) (L R : Observable N)
open TargetThinVolume

theorem suppression (hc : IsCutoff c) {r : ℕ} (hr : 0 < r)
    (hw : w.Pairwise (clearance t x r)) (hs : clearWord t x F w L R β c)
    (hF : ∀ a ∈ w, Tame (F a)) (hL : Tame L) (hR : Tame R)
    {A H : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hv : ∀ k, 1 ≤ k → 2*k ≤ (marked t x w).card → ∀ l, orders (marked t x w) k l →
      variation β c (fun U => word l * originalProduct F w L R U) ≤
        A * H^k * ‖vacuum N β c‖)
    (small : ((marked t x w).card:ℝ)^2 * penalty r * H ≤ 2) :
    ‖expectation β c (reducedProduct t x F w L R) -
      expectation β c (originalProduct F w L R)‖ ≤
    301 * A * ((marked t x w).card:ℝ)^2 * H * Real.exp (-rate * r) := by
  have h := original_price t x F w L R hc hr hw hs hF hL hR
    (B := fun k => A * H^k) hv
  refine (h.trans (linear_bound ha (penalty_nonneg r) hh (fun _ _ _ => le_rfl) small)).trans ?_
  calc
    _ ≤ A * (((marked t x w).card:ℝ)^2 *
          (301 * Real.exp (-rate * r)) * H) := by
      gcongr
      exact penalty_exp r
    _ = _ := by ring

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.suppression
