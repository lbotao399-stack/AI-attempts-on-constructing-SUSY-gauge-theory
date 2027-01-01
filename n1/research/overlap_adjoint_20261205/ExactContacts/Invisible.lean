import ExactContacts.Stripe

/-! # All clover derivatives vanish on the alternating configuration -/

noncomputable section
open scoped Matrix
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1GaugeAdmissionU01
namespace ExactContacts
variable {n : ℕ} [NeZero n]

theorem reverse_edge (U : Config n) (x : Site n) (s : Step) :
    edge U (move x s) (inverseStep s) = star (edge U x s) := by
  rcases s with ⟨μ, _|_⟩ <;> simp [edge, move, inverseStep, retreat_advance]

theorem loop_expand (U : Config n) (x : Site n) (s t : Step) :
    holonomy U x [s,t,inverseStep s,inverseStep t] =
      edge U x s * (edge U (move x s) t * (star (edge U (move x t) s) * star (edge U x t))) := by
  have a : move (move (move x s) t) (inverseStep s) = move x t := by
    rw [step_commutes x s t, undo]
  simp only [holonomy, a, reverse_edge, mul_one]
  rw [step_commutes x s t, reverse_edge]

set_option maxHeartbeats 750000 in
theorem four_loops (he : Even n) (u : SU2) (x : Site n) (μ ν : Fin 4) :
    let U := alternating n u
    let A := fundamental (U (x,μ))
    let B := fundamental (U (advance x ν,μ))
    let C := fundamental (U (x,ν))
    let D := fundamental (U (advance x μ,ν))
    let l := fun i => holonomy U x (cloverLeaves μ ν i)
    l 0 = A * (D * (star B * star C)) ∧
    l 1 = C * (star B * (star D * A)) ∧
    l 2 = star A * (star D * (B * C)) ∧
    l 3 = star C * (B * (D * star A)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact loop_expand (alternating n u) x (μ,true) (ν,true)
  · have e := loop_expand (alternating n u) x (ν,true) (μ,false)
    simp only [edge, move, ↓reduceIte, Bool.false_eq_true, same_line, star_star] at e
    simp only [opposite_sites he] at e
    exact e
  · have e := loop_expand (alternating n u) x (μ,false) (ν,false)
    simp only [edge, move, ↓reduceIte, Bool.false_eq_true, same_line, star_star] at e
    simp only [opposite_sites he] at e
    exact e
  · have e := loop_expand (alternating n u) x (ν,false) (μ,true)
    simp only [edge, move, ↓reduceIte, Bool.false_eq_true, same_line, star_star] at e
    simp only [opposite_sites he] at e
    exact e

theorem stripe_clover (he : Even n) (u : SU2) (x : Site n) (μ ν : Fin 4) :
    clover (alternating n u) x μ ν = 0 := by
  obtain ⟨a,b,c,d⟩ := four_loops he u x μ ν
  dsimp only at a b c d
  rw [clover, Fin.sum_univ_four, a,b,c,d, ← smul_zero (1/8 : ℂ)]
  congr 1
  by_cases m : μ = 0
  · by_cases k : ν = 0
    · subst μ; subst ν
      have e : alternating n u (advance x 0,0) = alternating n u (x,0) := by
        simp only [alternating, coord_unchanged _ (show (0 : Fin 4) ≠ 1 by decide)]
      rw [e]
      simp only [star_mul, star_star, mul_assoc]
      abel
    · simp only [other_link u _ k, star_one, mul_one, one_mul, star_mul, star_star]
      abel
  · simp only [other_link u _ m, star_one, mul_one, one_mul, star_mul, star_star]
    abel

theorem stripe_curvature (he : Even n) (u : SU2) (x : Site n) (μ ν : Fin 4) (i : Fin 3) :
    curvatureCoord (alternating n u) x μ ν i = 0 := by
  simp [curvatureCoord, stripe_clover he, traceReal]

theorem stripe_derivatives (he : Even n) (u : SU2) (ds : List (Fin 4))
    (μ ν : Fin 4) (x : Site n) (i : Fin 3) :
    ds.foldr (colorDiff (alternating n u))
      (fun y j => (curvatureCoord (alternating n u) y μ ν j : ℂ)) x i = 0 := by
  induction ds generalizing x i with
  | nil => simp [stripe_curvature he]
  | cons ρ ds ih => simp [colorDiff, ih]

end ExactContacts
