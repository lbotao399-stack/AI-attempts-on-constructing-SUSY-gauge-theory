import TargetVacuumContinuation.Compose

/-! The uniform compensated cap is a single estimate for all three indices, both signs and the entire ball. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open TargetReconstruction.Energy Set
variable {P : Schedules} (H : Continuations P)

def UniformCap : Prop :=
  ∃ M : ℝ, ∀ l i N, ∀ z ∈ Metric.ball (0 : ℂ) P.R, ∀ p : Bool,
    ‖vacuum H p l i N z‖ ≤ Real.exp (M * P.family.V i)

/-- The literal type of the size clause of the original structure. -/
def Size (P : Schedules) : Prop :=
  ∃ M : ℝ, ∀ l i N, DifferentiableOn ℂ (P.F l i N) (Metric.ball 0 P.R) ∧
    DifferentiableOn ℂ (P.FP l i N) (Metric.ball 0 P.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) P.R, ‖P.F l i N z‖ ≤ Real.exp (M * P.family.V i) ∧
      ‖P.FP l i N z‖ ≤ Real.exp (M * P.family.V i)

theorem size_iff : Size (continued H) ↔ UniformCap H := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨M,fun l i N z hz p => ?_⟩
    cases p
    · exact ((h l i N).2.2 z hz).1
    · exact ((h l i N).2.2 z hz).2
  · rintro ⟨M,h⟩
    exact ⟨M,fun l i N => ⟨hol H false l i N, hol H true l i N,
      fun z hz => ⟨h l i N z hz false,h l i N z hz true⟩⟩⟩

theorem estimated {P : Schedules} (a : P.Estimates) : Size P := a.size

theorem raw_iff : UniformCap H ↔ ∃ M : ℝ, ∀ l i N, ∀ z ∈ Metric.ball (0 : ℂ) P.R,
    ∀ p : Bool, ‖Z p (P.n l i N) P.c (P.b l i N z)‖ ≤
      Real.exp (M * P.family.V i + (H.u l i N z).re) := by
  unfold UniformCap vacuum
  simp only [norm_mul, Complex.norm_exp, Complex.neg_re, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _), Real.exp_add, mul_comm]

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.UniformCap
#print axioms TargetVacuumContinuation.Size
#print axioms TargetVacuumContinuation.size_iff
#print axioms TargetVacuumContinuation.estimated
#print axioms TargetVacuumContinuation.raw_iff
