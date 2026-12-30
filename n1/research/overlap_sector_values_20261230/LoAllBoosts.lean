import LoRealOrbit
import LoOffset

/-!
# Euclidean symmetry also holds after translating the test by any boost
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzReflect
variable {T : Theory} {V : ℂ → T.H} {v : T.H} {G : ℝ → T.H} {r δ t : ℝ}

theorem transfer (p : 0 < r) (d : DifferentiableOn ℂ V (Metric.ball 0 r))
    (u : ∀ y : ℝ, |y| < r → V (it y) = T.U.lor (boost y) v)
    (e : ∀ s : ℝ, |s| < r → ∀ x : ℝ, |x| < δ → |x+s| < δ →
      ⟪G x,V s⟫_ℂ = ⟪G (x+s),v⟫_ℂ)
    (ht : |t| < δ) : ∀ᶠ s : ℝ in 𝓝 0, ∀ y : ℝ,
      ⟪G (t+s),T.U.lor (boost y) v⟫_ℂ = ⟪G t,T.U.lor (boost y) (V s)⟫_ℂ := by
  let b := min (r/2) ((δ-|t|)/2)
  have bp : 0 < b := lt_min (half_pos p) (by linarith)
  have bq : b ≤ r/2 := min_le_left _ _
  have bk : b ≤ (δ-|t|)/2 := min_le_right _ _
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) bp] with s h
  have hs : |s| < b := by simpa [Metric.mem_ball,Real.dist_eq] using h
  have hsz : ‖(s:ℂ)‖ < r/2 := by simpa using hs.trans_le bq
  have a (w : T.H) {z : ℂ} (hz : ‖z‖ < r/2) :
      AnalyticOnNhd ℝ (fun y => ⟪w,T.U.lor (boost y) (V z)⟫_ℂ) univ := by
    intro y hy
    exact (((innerSL ℂ w).restrictScalars ℝ).analyticAt _).comp (orbit p d u hz y hy)
  have a₀ := a (G (t+s)) (z := 0) (by simpa using half_pos p)
  rw [at_zero p u] at a₀
  intro y
  refine a₀.eqOn_of_preconnected_of_eventuallyEq (a (G t) hsz)
    isPreconnected_univ (mem_univ (0:ℝ)) ?_ (mem_univ y)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) bp] with x hx
  have j : |x| < b := by simpa [Metric.mem_ball,Real.dist_eq] using hx
  rw [← u x (by linarith),← vertical p d u x (j.trans_le bq) hsz]
  exact offset d e ht bp bq bk hs (it x) (by rwa [it_norm])

#print axioms LorentzReflect.transfer
end LorentzReflect
