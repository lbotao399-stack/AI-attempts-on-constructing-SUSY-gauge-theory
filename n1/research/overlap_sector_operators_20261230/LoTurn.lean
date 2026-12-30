import LoAxis
import LoPeriod
import LoMoment

/-!
# Local spectral data imply constancy over a full turn and zero for odd words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzCorner
variable {T : Theory} {c : ℝ → T.H}

theorem at_max (q : Turn T c) (a : ℝ) (m : ∀ b, ‖c b‖ ^ 2 ≤ ‖c a‖ ^ 2) :
    T.U.lor axis (c a) = c a ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → c (a+t) = c a := by
  obtain ⟨μ,f,d,δ,h,e⟩ := q.2.2 a
  have mass : ‖c a‖ ^ 2 = ∫ _ : ℝ, (1:ℝ) ∂μ := by
    simpa using (e 0 (by simpa using h)).2.1
  have bound (t : ℝ) (k : |t| < δ) :
      ∫ s, Real.exp (-2 * t * s) ∂μ ≤ ∫ _ : ℝ, (1:ℝ) ∂μ := by
    rw [← (e t k).2.1,← mass]
    exact m _
  have hp : |δ/2| < δ := by rw [abs_of_pos (by positivity)];linarith
  have hn : |-(δ/2)| < δ := by rwa [abs_neg]
  have zero := support (half_pos h) (e _ hp).1 (e _ hn).1 (bound _ hp) (bound _ hn)
  have collapse (g : ℝ → ℝ) (hg : g 0 = 1) : ∫ s, g s ∂μ = ‖c a‖ ^ 2 := by
    rw [mass]
    apply integral_congr_ae
    filter_upwards [zero] with s z
    exact (congrArg g z).trans hg
  constructor
  · apply equal (T := T) (by rw [LinearIsometryEquiv.norm_map])
    rw [d]
    exact collapse _ (by simp)
  · refine ⟨δ,h,fun t ht => ?_⟩
    apply equal (T := T)
    · rw [(e t ht).2.1]
      exact collapse _ (by simp)
    · rw [(e t ht).2.2]
      exact collapse _ (by simp)

theorem turn : TurnClaim := by
  intro T c q
  have e := rigid q (fun a m => (at_max q a m).2)
  refine ⟨e,?_,all_lorentz (at_max q 0 (fun b => by rw [e b])).1⟩
  intro h
  rw [e] at h
  have d : (2:ℂ) • c 0 = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp d).resolve_left (by norm_num)

#print axioms LorentzCorner.at_max
#print axioms LorentzCorner.turn
end LorentzCorner
