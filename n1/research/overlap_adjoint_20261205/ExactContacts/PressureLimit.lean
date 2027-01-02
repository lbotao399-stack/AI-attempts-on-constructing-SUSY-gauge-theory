import ExactContacts.PressureAnchor

/-!
# Equivalence of physical limits under real coupling changes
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

variable {ε : ℝ}

open LatticeDag.Energy

def partitionRatio (tr : Trajectory) (i j : ℕ) := ratio (tr.size i j) (tr.β i j)

theorem ratio_pos (tr : Trajectory) (i j : ℕ) : 0 < partitionRatio tr i j :=
  positive_ratio (tr.lattice i j) (tr.β_nonneg i j)

theorem ratio_limit {f : ℕ → ℝ} (p : ∀ j, 0 < f j) {r : ℝ} (a : 0 < r) :
    Tendsto (fun j => Real.log (f j)) atTop (𝓝 (Real.log r)) ↔ Tendsto f atTop (𝓝 r) := by
  constructor
  · intro v
    simpa only [Real.exp_log (p _),Real.exp_log a] using v.rexp
  exact fun v => v.log a.ne'

theorem choice_equivalent (tr u : Trajectory)
    (p : ∀ i, Tendsto (fun j => Real.log (partitionRatio tr i j) -
      Real.log (partitionRatio u i j)) atTop (𝓝 0))
    (v : ∀ i, Tendsto (fun j => energy tr i j - energy u i j) atTop (𝓝 0)) :
    Choice tr ↔ Choice u := by
  have w (i : ℕ) (r : ℝ) (a : 0 < r) :
      Tendsto (partitionRatio tr i) atTop (𝓝 r) ↔ Tendsto (partitionRatio u i) atTop (𝓝 r) :=
    (ratio_limit (ratio_pos tr i) a).symm.trans
      ((same_limit (p i) _).trans (ratio_limit (ratio_pos u i) a))
  constructor
  · intro h
    obtain ⟨e,z,b⟩ := h.energy
    refine ⟨?_,e,z.mono (fun i y => (same_limit (v i) _).mp y),b⟩
    filter_upwards [h.ratio] with i t
    obtain ⟨r,a,j⟩ := t
    exact ⟨r,a,(w i r a).mp j⟩
  intro h
  obtain ⟨e,z,b⟩ := h.energy
  refine ⟨?_,e,z.mono (fun i y => (same_limit (v i) _).mpr y),b⟩
  filter_upwards [h.ratio] with i t
  obtain ⟨r,a,j⟩ := t
  exact ⟨r,a,(w i r a).mpr j⟩

theorem moved_limit (tr : Trajectory) (i : ℕ) {r t : ℕ → ℝ}
    (p : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, region (tr.size i j) (tr.β i j) (r j) ε)
    (w : ∀ᶠ j in atTop, |t j| ≤ r j) :
    Tendsto (fun j => movedEnergy tr i j (t j) - energy tr i j) atTop (𝓝 0) := by
  have a : Tendsto (fun j => logDeriv (ratio (tr.size i j)) (tr.β i j+t j) -
      logDeriv (ratio (tr.size i j)) (tr.β i j)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε u => ?_
    filter_upwards [p _ (half_pos u),w] with j v b
    rw [Real.dist_eq,sub_zero]
    by_cases d : t j = 0
    · simpa only [d,add_zero,sub_self,abs_zero] using u
    exact (v _ d b).2.trans_lt (half_lt_self u)
  have b := (a.const_mul (-(3 / (4 * Real.pi ^ 2)))).div_const (tr.side i^4)
  simp only [mul_zero,zero_div,mul_sub,sub_div] at b
  exact b

end TiltLaw

end ExactContacts.Curvature
