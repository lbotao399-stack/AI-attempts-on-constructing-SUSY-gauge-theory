import XuGap.Sprint78EffectiveError

/-!
# A two-sided certificate on the original occupied projection
-/
noncomputable section
namespace XuGap.Sprint78
open scoped InnerProductSpace ComplexConjugate
open Submodule Module XuGap.Sprint26 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n K : ℕ} {U : Config n} {B ε t : ℝ}

variable [NeZero n]

/-- The left endpoint acts on every opposite vector and every vector
perpendicular to the missing space. A single nonzero vector in both
test sets realizes the upper estimate. Both endpoints are in units 1/n. -/
def bracket (M : Op n) (a b : ℝ) : Prop :=
  (∀ w ∈ (physicalPlus n)ᗮ, a*‖w‖ ≤ (n:ℝ)*‖w - onFields M w‖) ∧
  (∀ x ∈ (missing M)ᗮ, a*‖x‖ ≤ (n:ℝ)*‖bandDirac M x‖) ∧
  ∃ z ∈ (physicalPlus n)ᗮ, z ≠ 0 ∧ z ∈ (missing M)ᗮ ∧
    (n:ℝ)*‖bandDirac M z‖ ≤ b*‖z‖

set_option maxHeartbeats 600000 in
theorem effective_bracket (s : Selection) (g : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    let t := (1+s.D*s.C)*s.ε
    bracket d.F (effective d.F / (1+18*t^2)) (effective d.F / (1-t^2)) := by
  let t := (1+s.D*s.C)*s.ε
  let a := effective d.F / (1+18*t^2)
  have ht : 0 ≤ t := s.shift.2.2.1
  have cap : t ≤ 1/1024 := s.shift.2.2.2.1
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have np : 0 < (n:ℝ) := by linarith
  have ep : 0 ≤ effective d.F := by unfold effective; positivity
  obtain ⟨et,z,hz,nz,mz,upper⟩ := actual_witness s g d q
  have h : 0 < 1-t^2 := by nlinarith
  have ub : (n:ℝ)*‖bandDirac d.F z‖ ≤ effective d.F / (1-t^2)*‖z‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h, mul_comm _ (1-t^2)]
    exact upper
  change bracket d.F a (effective d.F / (1-t^2))
  by_cases ha : 0 < a
  · have den : 0 < 1+18*t^2 := by positivity
    have aeq : a * (1+18*t^2) = effective d.F := div_mul_cancel₀ _ den.ne'
    have price : a^2 * (1+36*t^2-36*a^2) ≤ (effective d.F)^2 := by
      have h1 : 1+36*t^2-36*a^2 ≤ (1+18*t^2)^2 := by
        linarith only [sq_nonneg a,sq_nonneg (t^2)]
      exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg a)).trans_eq
        (by rw [← mul_pow, aeq])
    have lt : a < 1/6 := by
      change effective d.F ≤ t at et
      linarith only [aeq,et,cap,mul_nonneg ha.le (sq_nonneg t)]
    obtain ⟨_,_,_,hm,lm,_⟩ := original_tests s g d q
    have read : ∀ b ∈ trialMinus n, effective d.F * ‖b‖ ≤
        (n:ℝ) * ‖pr (receiver (physicalPlus n) (occupied d.F) (trialMinus n))
          (pr (occupied d.F) b)‖ := by
      intro b hb
      rw [receiver_scalar d 1 b hb, effective, mul_assoc]
    have opp := priced_gap hn (trial_minus n) hm lm read ha lt ep price
    have cp : 0 < a/n := by positivity
    have c1 : a/n ≤ 1 := by rw [div_le_one np]; linarith
    have act := band_binding (physicalPlus n) (occupied d.F) (onFields d.F)
      (bandDirac d.F) (band_graph d).1 (band_action d.F)
    refine ⟨?_,?_,z,hz,nz,mz,ub⟩
    · intro w hw
      have x := opp w hw
      rw [div_mul_eq_mul_div, div_le_iff₀ np, mul_comm _ (n:ℝ), pr_other,
        show pr (occupied d.F) = onFields d.F from LinearMap.ext (band_graph d).1] at x
      exact x
    · intro x hx
      have b := (overlap_full_gap cp c1 opp).2 x hx
      rw [div_mul_eq_mul_div, div_le_iff₀ np, mul_comm _ (n:ℝ), ← act] at b
      exact b
  · have small (y : Fields n) : a * ‖y‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) (norm_nonneg y)
    exact ⟨fun w _ => (small w).trans (mul_nonneg np.le (norm_nonneg _)),
      fun x _ => (small x).trans (mul_nonneg np.le (norm_nonneg _)),z,hz,nz,mz,ub⟩

omit [NeZero n] in
theorem widen {M : Op n} {a b l u : ℝ} (h : bracket M a b)
    (hl : l ≤ a) (hu : b ≤ u) : bracket M l u := by
  obtain ⟨opp,full,z,hz,nz,mz,up⟩ := h
  exact ⟨fun w hw => (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans (opp w hw),
    fun x hx => (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans (full x hx),
    z,hz,nz,mz,up.trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))⟩

end XuGap.Sprint78
end

#print axioms XuGap.Sprint78.bracket
#print axioms XuGap.Sprint78.effective_bracket
#print axioms XuGap.Sprint78.widen
