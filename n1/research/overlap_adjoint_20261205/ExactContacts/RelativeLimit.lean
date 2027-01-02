import ExactContacts.MagneticDisk

/-!
# Relative convergence of the physical pair at the unshifted coupling
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

open scoped ComplexOrder
variable {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test} {i N : ℕ}

theorem relative_limit (v : Marked.Profiles X.d f g) (h : f ≠ 0) (j : g ≠ 0)
    (d : 2*X.d ≤ Q.tr.side i) {z : ℕ → ℂ}
    (a : Tendsto (fun N => ‖z N‖ * (X.size N:ℝ)^4 / Q.tr.β i N) atTop (𝓝 0)) :
    Tendsto (fun N => magneticPair X i N f g (Q.tr.β i N+z N) / X.pair i N f g)
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε p
  let r := min (1/2) (ε/8)
  have q : 0 < r := lt_min (by norm_num) (by positivity)
  obtain ⟨c,t,s⟩ := magnetic_disk q (min_le_left _ _)
  filter_upwards [s v h j i d,a.eventually_le_const t] with N e b
  rw [dist_eq_norm]
  apply ((e.2.2 (z N) ((div_le_iff₀ e.1).mp b)).2.2).trans_lt
  linarith only [p,show r ≤ ε/8 from min_le_right _ _]

theorem unchanged_limit (v : Marked.Profiles X.d f g) (d : 2*X.d ≤ Q.tr.side i)
    {z : ℕ → ℂ} {L : ℂ}
    (a : Tendsto (fun N => ‖z N‖ * (X.size N:ℝ)^4 / Q.tr.β i N) atTop (𝓝 0)) :
    Tendsto (fun N => magneticPair X i N f g (Q.tr.β i N+z N)) atTop (𝓝 L) ↔
      Tendsto (fun N => X.pair i N f g) atTop (𝓝 L) := by
  by_cases u : f = 0 ∨ g = 0
  · simp only [←original_source v d,magnetic_zero u]
  push_neg at u
  have t := relative_limit v u.1 u.2 d a
  have s := t.eventually_ne one_ne_zero
  constructor
  · intro l
    have r := l.div t one_ne_zero
    rw [div_one] at r
    apply r.congr'
    filter_upwards [s] with N m
    exact div_div_cancel₀ (div_ne_zero_iff.mp m).1
  intro l
  have r := t.mul l
  rw [one_mul] at r
  apply r.congr'
  filter_upwards [s] with N m
  exact div_mul_cancel₀ _ (div_ne_zero_iff.mp m).2

end TiltLaw

end ExactContacts.Curvature
