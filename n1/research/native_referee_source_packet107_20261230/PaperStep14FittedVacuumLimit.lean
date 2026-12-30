import PaperStep14ActualHolomorphicFit
import PaperStep14ComplexVacuumNormalFamily

/-! The actual Step13 fitted trial return is bound to the Step14
undivided complex vacuum. Every depth and physical period uses its
own real reference and actual correction array; only the smaller
displacement disk is common. No cross-period equality of mesh
frequencies or vacua is used. -/
noncomputable section
open Set Filter Topology Metric
namespace Paper.Step14FittedVacuumLimit
open Paper.Step13TraceCore Paper.Step13ScalarAssembly
open Paper.Step14ActualHolomorphicFit

theorem fitted_vacuum_limits (k:ℕ→ℕ→ℕ)
    (P:(p n:ℕ)→ActualFit (k p n))
    (Raw u:(p n:ℕ)→Trial (k p n)→ℂ)
    (S:(p n:ℕ)→Set (Trial (k p n)))
    (M:ℕ→ℝ) (r R:ℝ) (hr:0≤r) (hR:0<R) (hM:∀ p,0≤M p)
    (hDisk:∀ p n,r+2*R≤(P p n).r 0/8)
    (hΔ:∀ p n j,j<k p n→DifferentiableOn ℂ
      (fun b=>(P p n).delta b j) (tailBox j (P p n).c (P p n).R))
    (hRaw:∀ p n,DifferentiableOn ℂ (Raw p n) (S p n))
    (hu:∀ p n,DifferentiableOn ℂ (u p n) (S p n))
    (hbox:∀ p n,box (P p n).c (P p n).R⊆S p n)
    (hbound:∀ p n z,z∈closedBall (0:ℂ) (r+R)→
      ‖compensated (P p n) (Raw p n) (u p n) z‖≤M p) :
    ∃ φ:ℕ→ℕ,StrictMono φ ∧ ∃ Δ:ℕ→ℂ→ℂ,
      ∀ p,TendstoUniformlyOn
        (fun n z=>compensated (P p (φ n)) (Raw p (φ n)) (u p (φ n)) z)
        (Δ p) atTop (closedBall 0 r) ∧
      DifferentiableOn ℂ (Δ p) (ball 0 r) := by
  apply Paper.Step14ComplexVacuumNormalFamily.actual_undivided_vacuum_limits
    (fun p n=>compensated (P p n) (Raw p n) (u p n)) M r R hr hR hM
  · intro p n
    exact (compensated_holomorphic (P p n) (hΔ p n) (Raw p n) (u p n)
      (S p n) (hRaw p n) (hu p n) (hbox p n)).mono
      (ball_subset_ball (hDisk p n))
  · exact hbound

end Paper.Step14FittedVacuumLimit
#print axioms Paper.Step14FittedVacuumLimit.fitted_vacuum_limits
