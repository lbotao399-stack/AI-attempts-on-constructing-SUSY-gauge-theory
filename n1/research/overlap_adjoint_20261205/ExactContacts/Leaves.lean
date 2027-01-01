import ExactContacts.Plaquette

/-! # Rebase each native clover leaf at the positive plaquette -/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1GaugeAdmissionU01
namespace ExactContacts

variable {n : ℕ} [NeZero n]

theorem backward_commute (x : Site n) (μ ν : Fin 4) :
    advance (retreat x μ) ν = retreat (advance x ν) μ := by
  rw [← retreat_advance (advance (retreat x μ) ν) μ, advance_comm, advance_retreat]

theorem two_retreat (x : Site n) (μ ν : Fin 4) :
    retreat (retreat x μ) ν = retreat (retreat x ν) μ := by
  rw [← retreat_advance (retreat (retreat x μ) ν) μ, backward_commute, advance_retreat]

def inverseStep (s : Step) : Step := (s.1, !s.2)

theorem undo (x : Site n) (s : Step) : move (move x s) (inverseStep s) = x := by
  rcases s with ⟨μ, _|_⟩ <;> simp [move, inverseStep, advance_retreat, retreat_advance]

theorem step_commutes (x : Site n) (s t : Step) : move (move x s) t = move (move x t) s := by
  rcases s with ⟨μ, _|_⟩ <;> rcases t with ⟨ν, _|_⟩
  · exact two_retreat x μ ν
  · exact backward_commute x μ ν
  · exact (backward_commute x ν μ).symm
  · exact advance_comm x μ ν

/-- Only the trace is rebased. The actual matrices need parallel transport. -/
theorem rotate_leaf (U : Config n) (x : Site n) (s t : Step) :
    traceReal (holonomy U x [s,t,inverseStep s,inverseStep t]) =
    traceReal (holonomy U (move x s) [t,inverseStep s,inverseStep t,inverseStep (inverseStep s)]) := by
  have a : move (move (move x s) t) (inverseStep s) = move x t := by
    rw [step_commutes x s t, undo]
  have b : inverseStep (inverseStep s) = s := by simp [inverseStep]
  simp only [traceReal, holonomy, a, undo, b, mul_one]
  rw [Matrix.trace_mul_comm (edge U x s)]
  simp only [mul_assoc]

theorem leaf_one (U : Config n) (x : Site n) (μ ν : Fin 4) :
    traceReal (holonomy U x (cloverLeaves μ ν 1)) =
      traceReal (plaquette U (retreat x μ) μ ν) := by
  rw [← first_leaf_plaquette]
  have e := rotate_leaf U (retreat x μ) (μ,true) (ν,true)
  rw [show move (retreat x μ) (μ,true) = x from advance_retreat x μ] at e
  exact e.symm

theorem leaf_two (U : Config n) (x : Site n) (μ ν : Fin 4) :
    traceReal (holonomy U x (cloverLeaves μ ν 2)) =
      traceReal (plaquette U (retreat (retreat x μ) ν) μ ν) := by
  rw [two_retreat, ← leaf_one]
  have e := rotate_leaf U (retreat x ν) (ν,true) (μ,false)
  rw [show move (retreat x ν) (ν,true) = x from advance_retreat x ν] at e
  exact e.symm

theorem leaf_three (U : Config n) (x : Site n) (μ ν : Fin 4) :
    traceReal (holonomy U x (cloverLeaves μ ν 3)) =
      traceReal (plaquette U (retreat x ν) μ ν) := by
  rw [← first_leaf_plaquette]
  exact rotate_leaf U x (ν,false) (μ,true)

theorem face_sum (U : Config n) (x : Site n) (μ ν : Fin 4) :
    (∑ p : Fin 4, (4 - traceReal (holonomy U x (cloverLeaves μ ν p)) ^ 2)) =
      fourFaces U x μ ν := by
  rw [Fin.sum_univ_four, first_leaf_plaquette, leaf_one, leaf_two, leaf_three]
  unfold fourFaces face
  ring

theorem based_holonomy (U : Config n) (x : Site n) (l : List Step) :
    ∃ u : SU2, holonomy U x l = fundamental u := by
  induction l generalizing x with
  | nil => exact ⟨1, rfl⟩
  | cons s l ih =>
    obtain ⟨u,h⟩ := ih (move x s)
    rw [holonomy, h, edge]
    split
    · exact ⟨U (x,s.1) * u, rfl⟩
    · exact ⟨(U (retreat x s.1,s.1))⁻¹ * u, rfl⟩

end ExactContacts
