import TargetVacuumContinuation.Size

/-! The original real-interval data determine the compensated functions wherever they are analytic. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open TargetReconstruction.Energy Set
variable {P : Schedules} (H : Continuations P)

theorem fixed_values (p : Bool) (l i N : ℕ) (f : ℂ → ℂ)
    (lo : 0 ≤ P.lo) (ab : P.lo < P.hi) (hi : P.hi ≤ P.R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 P.R))
    (eq : ∀ t ∈ Icc P.lo P.hi, f t = if p then P.FP l i N t else P.F l i N t) :
    EqOn f (vacuum H p l i N) (Metric.ball 0 P.R) :=
  interval_unique lo ab hi hf (hol H p l i N)
    (fun t ht => (eq t ht).trans (reading H p l i N ht).symm)

theorem independent (G : Continuations P) (lo : 0 ≤ P.lo) (ab : P.lo < P.hi)
    (hi : P.hi ≤ P.R) (p : Bool) (l i N : ℕ) :
    EqOn (vacuum G p l i N) (vacuum H p l i N) (Metric.ball 0 P.R) :=
  fixed_values H p l i N _ lo ab hi (hol G p l i N) (fun _ => reading G p l i N)

theorem necessary (a : P.Estimates) : UniformCap H := by
  have ab : P.lo < P.hi := by linarith [a.C₁, a.space]
  have hi : P.hi ≤ P.R := by linarith [a.hi, a.R]
  obtain ⟨M,h⟩ := a.size
  refine ⟨M, fun l i N z hz p => ?_⟩
  obtain ⟨ha,hp,t⟩ := h l i N
  cases p
  · rw [← fixed_values H false l i N _ a.lo ab hi ha (fun _ _ => rfl) hz]
    exact (t z hz).1
  · rw [← fixed_values H true l i N _ a.lo ab hi hp (fun _ _ => rfl) hz]
    exact (t z hz).2

theorem real_readings (l i N : ℕ) {δ : ℝ} (h : δ ∈ Icc P.lo P.hi) :
    (continued H).F l i N δ = P.F l i N δ ∧
    (continued H).FP l i N δ = P.FP l i N δ :=
  ⟨reading H false l i N h,reading H true l i N h⟩

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.fixed_values
#print axioms TargetVacuumContinuation.independent
#print axioms TargetVacuumContinuation.necessary
#print axioms TargetVacuumContinuation.real_readings
