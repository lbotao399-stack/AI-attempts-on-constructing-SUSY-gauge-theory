import LoVertical
import LoAxis

/-!
# The maximum modulus principle on a small disc at a peak of the real orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzCorner
namespace LorentzGerm
variable {T : Theory} {c : ℝ → T.H}

theorem peak (h : Disc T c) (a : ℝ) (m : ∀ b, ‖c b‖ ≤ ‖c a‖) :
    (∀ A, T.U.lor A (c a) = c a) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → c (a+t) = c a := by
  obtain ⟨δ,p,W,d,r⟩ := h.2 a
  have e : W 0 = c a := by simpa using (r 0 (by simpa using p)).1
  have u : ∀ t : ℝ, |t| < δ → W (it t) = T.U.lor (boost t) (c a) := fun t k => (r t k).2
  have bound : IsMaxOn (norm ∘ W) (Metric.ball 0 (δ/2)) 0 := by
    intro z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    have j : |z.re| < δ := (Complex.abs_re_le_norm z).trans_lt (by linarith)
    change ‖W z‖ ≤ ‖W 0‖
    rw [modulus p d u hz,(r z.re j).1,e]
    exact m _
  letI : InnerProductSpace ℝ T.H := InnerProductSpace.rclikeToReal ℂ T.H
  have flat := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball _ _).isPreconnected Metric.isOpen_ball
    (d.mono (Metric.ball_subset_ball (show δ/2 ≤ δ by linarith)))
    (Metric.mem_ball_self (half_pos p)) bound
  have fixed (z : ℂ) (k : ‖z‖ < δ/2) : W z = c a :=
    (flat (show z ∈ Metric.ball 0 (δ/2) by rwa [Metric.mem_ball,dist_zero_right])).trans e
  constructor
  · apply all_lorentz
    rw [← boost_axis]
    apply near (half_pos p)
    intro t k
    rw [← u t (by linarith)]
    exact fixed _ (by rwa [it_norm])
  · refine ⟨δ/2,half_pos p,?_⟩
    intro t k
    rw [← (r t (by linarith)).1]
    exact fixed _ (by rwa [Complex.norm_real,Real.norm_eq_abs])

#print axioms LorentzGerm.peak
end LorentzGerm
