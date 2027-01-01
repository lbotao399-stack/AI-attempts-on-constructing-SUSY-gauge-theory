import ExactContacts.Witness

/-!
# An admitted alternating configuration with zero clover everywhere

Links in direction 0 alternate between one group element and the
identity as the coordinate in direction 1 changes. Every other link
is the identity. The pattern is periodic on every even lattice.
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU2GaugeMass
namespace ExactContacts

variable {n : ℕ}

def alternating (n : ℕ) (u : SU2) : Config n :=
  fun l => if l.2 = 0 ∧ (coord l.1 1).val % 2 = 0 then u else 1

theorem other_link (u : SU2) (x : Site n) {μ : Fin 4} (h : μ ≠ 0) :
    fundamental (alternating n u (x,μ)) = 1 := by
  rw [alternating, if_neg fun e => h e.1]
  rfl

variable [NeZero n]

theorem same_line (u : SU2) (x : Site n) (μ : Fin 4) :
    alternating n u (retreat x μ, μ) = alternating n u (x,μ) := by
  by_cases d : μ = 0
  · subst μ
    have e := coord_unchanged (retreat x 0) (show (0:Fin 4) ≠ 1 by decide)
    rw [advance_retreat] at e
    simp only [alternating, e]
  · simp [alternating, d]

theorem opposite_sites (he : Even n) (u : SU2) (x : Site n) (μ ν : Fin 4) :
    alternating n u (retreat x μ,ν) = alternating n u (advance x μ,ν) := by
  have e : (coord (retreat x μ) 1).val % 2 = (coord (advance x μ) 1).val % 2 := by
    by_cases d : μ = 1
    · subst μ
      have t := step_mod_two he (retreat x 1) 1
      rw [advance_retreat] at t
      rw [step_mod_two he]
      omega
    have t := coord_unchanged (retreat x μ) d
    rw [advance_retreat] at t
    rw [coord_unchanged _ d, t]
  simp only [alternating, e]

theorem stripe_other_face (u : SU2) (x : Site n) {μ ν : Fin 4} (d : μ < ν)
    (a : μ ≠ 0 ∨ ν ≠ 1) : plaquette (alternating n u) x μ ν = 1 := by
  have e : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) d)
  rw [plaquette, other_link u _ e, other_link u _ e, star_one, mul_one, mul_one]
  rcases a with a | a
  · rw [other_link u _ a, other_link u _ a, star_one, mul_one]
  · have k : alternating n u (advance x ν,μ) = alternating n u (x,μ) := by
      simp only [alternating, coord_unchanged _ a]
    rw [k, fund_unitaryR]

theorem stripe_face (he : Even n) (u : SU2) (x : Site n) :
    traceReal (plaquette (alternating n u) x 0 1) = traceReal (fundamental u) := by
  have a : (1 : Fin 4) ≠ 0 := by decide
  rw [plaquette, other_link u _ a, other_link u _ a, star_one, mul_one, mul_one]
  have e := step_mod_two he x 1
  have b : fundamental (1 : SU2) = 1 := rfl
  by_cases h : (coord x 1).val % 2 = 0
  · have t : (coord (advance x 1) 1).val % 2 ≠ 0 := by omega
    simp [alternating, h, t, b]
  · have t : (coord (advance x 1) 1).val % 2 = 0 := by omega
    simp [alternating, h, t, b, traceReal, Matrix.star_eq_conjTranspose,
      Matrix.trace_conjTranspose]

theorem stripe_positive (he : Even n) (u : SU2)
    (hu : (240 : ℝ)^2 * (2 - traceReal (fundamental u)) < 1) (β : ℝ) :
    0 < gaugeDensity β (alternating n u) := by
  unfold gaugeDensity
  refine Finset.prod_pos fun x _ => Finset.prod_pos fun μ _ => Finset.prod_pos fun ν _ => ?_
  split
  · next h =>
    refine mul_pos (Real.exp_pos _) ?_
    by_cases d : μ ≠ 0 ∨ ν ≠ 1
    · rw [stripe_other_face u x h d]
      exact collar_identity_positive
    push_neg at d
    apply inner_collar
    rw [d.1, d.2, stripe_face he]
    exact hu
  · exact one_pos

theorem stripe_value (he : Even n) (u : SU2) (x : Site n) :
    fourFaces (alternating n u) x 0 1 = 4 * (4 - traceReal (fundamental u) ^ 2) := by
  simp only [fourFaces, face, stripe_face he]
  ring

end ExactContacts
