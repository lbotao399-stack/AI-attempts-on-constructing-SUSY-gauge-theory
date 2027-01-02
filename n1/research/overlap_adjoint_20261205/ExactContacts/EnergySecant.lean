import ExactContacts.EnergyWindow

/-!
# A two-value evaluation of the original physical energy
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

def estimate (tr : Trajectory) (i N : ℕ) (t : ℝ) :=
  -(3 / (4 * Real.pi ^ 2)) * logStep (tr.size i N) (tr.β i N) t / tr.side i ^ 4

def movedEnergy (tr : Trajectory) (i N : ℕ) (t : ℝ) :=
  -(3 / (4 * Real.pi ^ 2)) * logDeriv (ratio (tr.size i N)) (tr.β i N + t) / tr.side i ^ 4

theorem estimates (tr : Trajectory) (i : ℕ) (s : ℕ → ℕ) {r t : ℕ → ℝ}
    (p : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, region (tr.size i (s j)) (tr.β i (s j)) (r j) ε)
    (w : ∀ᶠ j in atTop, t j ≠ 0 ∧ |t j| ≤ r j) :
    Tendsto (fun j => estimate tr i (s j) (t j) - energy tr i (s j)) atTop (𝓝 0) ∧
    Tendsto (fun j => movedEnergy tr i (s j) (t j) - energy tr i (s j)) atTop (𝓝 0) := by
  let z := fun j => logDeriv (ratio (tr.size i (s j))) (tr.β i (s j))
  have h (f : ℕ → ℝ) (e : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |f j-z j| ≤ ε) :
      Tendsto (fun j => -(3 / (4 * Real.pi ^ 2))*f j/tr.side i^4 - energy tr i (s j)) atTop
        (𝓝 0) := by
    have a : Tendsto (fun j => f j - z j) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε u => ?_
      filter_upwards [e _ (half_pos u)] with j k
      rw [Real.dist_eq,sub_zero]
      exact k.trans_lt (half_lt_self u)
    have b := (a.const_mul (-(3 / (4 * Real.pi ^ 2)))).div_const (tr.side i^4)
    simp only [mul_zero,zero_div,mul_sub,sub_div] at b
    exact b
  constructor
  · apply h (fun j => logStep (tr.size i (s j)) (tr.β i (s j)) (t j))
    intro ε u
    filter_upwards [p ε u,w] with j e d
    exact (e _ d.1 d.2).1
  apply h (fun j => logDeriv (ratio (tr.size i (s j))) (tr.β i (s j)+t j))
  intro ε u
  filter_upwards [p ε u,w] with j e d
  exact (e _ d.1 d.2).2

theorem same_limit {f g : ℕ → ℝ} (a : Tendsto (fun j => f j-g j) atTop (𝓝 0))
    (e : ℝ) : Tendsto f atTop (𝓝 e) ↔ Tendsto g atTop (𝓝 e) := by
  constructor
  · intro h
    simpa only [sub_sub_cancel,sub_zero] using h.sub a
  intro h
  simpa only [sub_add_cancel,zero_add] using a.add h

end TiltLaw

end ExactContacts.Curvature
