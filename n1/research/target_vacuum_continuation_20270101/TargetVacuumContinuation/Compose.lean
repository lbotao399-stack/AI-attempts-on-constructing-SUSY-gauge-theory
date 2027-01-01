import TargetVacuumContinuation.Identity
import TargetReconstruction.Statements.EnergyFamily

/-! The two specified continuations of the schedule data. The vacuum normalizer is shared. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open TargetReconstruction.Energy Set
/-- These are input hypotheses on the running coupling and scalar only. -/
structure Continuations (P : Schedules) where
  u : ℕ → ℕ → ℕ → ℂ → ℂ
  u_eq : ∀ l i N, ∀ t ∈ Icc P.lo P.hi, u l i N t = P.u l i N t
  u_hol : ∀ l i N, DifferentiableOn ℂ (u l i N) (Metric.ball 0 P.R)
  b_hol : ∀ l i N, DifferentiableOn ℂ (P.b l i N) (Metric.ball 0 P.R)

variable {P : Schedules} (H : Continuations P)

def vacuum (p : Bool) (l i N : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-H.u l i N z) * Z p (P.n l i N) P.c (P.b l i N z)

theorem hol (p : Bool) (l i N : ℕ) :
    DifferentiableOn ℂ (vacuum H p l i N) (Metric.ball 0 P.R) :=
  (H.u_hol l i N).neg.cexp.mul
    ((analytic p _ P.cutoff).comp_differentiableOn (H.b_hol l i N))

theorem reading (p : Bool) (l i N : ℕ) {t : ℝ} (h : t ∈ Icc P.lo P.hi) :
    vacuum H p l i N t = if p then P.FP l i N t else P.F l i N t := by
  have real := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (P.bare l i N t h))
  unfold vacuum
  rw [H.u_eq l i N t h, P.F_eq l i N t h,P.FP_eq l i N t h, ← real,real_value p _ P.cutoff]
  cases p <;> simp only [Bool.false_eq_true,if_false,if_true, Complex.ofReal_mul,
    Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_re]

/-- Only the values away from the real comparison interval can change. -/
def continued : Schedules := { P with
  F := vacuum H false
  FP := vacuum H true
  F_eq := fun l i N t h => (reading H false l i N h).trans (P.F_eq l i N t h)
  FP_eq := fun l i N t h => (reading H true l i N h).trans (P.FP_eq l i N t h) }

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.Continuations
#print axioms TargetVacuumContinuation.vacuum
#print axioms TargetVacuumContinuation.hol
#print axioms TargetVacuumContinuation.reading
#print axioms TargetVacuumContinuation.continued
