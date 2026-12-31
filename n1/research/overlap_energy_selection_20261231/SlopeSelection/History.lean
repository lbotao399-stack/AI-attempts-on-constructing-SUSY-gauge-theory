import SlopeSelection.Window

/-! Sum the guards before choosing a point. The number of terms is
linear in the number of comparison steps, while the remaining potential
shrinks geometrically. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

structure Sample (w : Window) where
  u : ℝ → ℝ
  g : ℝ → ℝ
  G : ℝ → ℝ
  cert : Control w.l w.r w.h w.K w.k w.M u g G

variable {w : Window}

def Moves (a b : Sample w) : Prop :=
  ∃ ξ, Stretch w.l w.r w.k (w.r-w.c) w.r ξ ∧
    ∀ x ∈ Horizon w, ξ x ≤ x ∧ 2*b.u x ≤ a.u (ξ x)

def Cheap (a : Sample w) (W ε : ℝ) : Prop :=
  ∀ x ∈ Icc w.l w.r, ∀ y ∈ Icc w.l w.r, x ≤ y → a.G x ≤ W → a.G y ≤ W →
    (∫ z in x..y, clip (a.g z)) ≤ a.u y - a.u x + ε

structure History (a : Sample w) (W ε : ℝ) (n : ℕ) where
  H : ℝ → ℝ
  cont : ContinuousOn H (Horizon w)
  cost : (∫ x in (w.r-w.c)..w.r, H x) ≤ plan w n
  guard : ∀ x ∈ Horizon w, a.G x ≤ H x
  residual : ∀ x ∈ Horizon w, H x ≤ W → a.u x ≤ (1/2 : ℝ)^n * W + ε

theorem horizon_bound (a : Sample w) :
    (∫ x in (w.r-w.c)..w.r, a.G x) ≤ w.M :=
  a.cert.budget.bound _ _ (by linarith [w.width,w.space])
    (by linarith [w.width]) le_rfl id (right_id w)

def initial (a : Sample w) (W : ℝ) {ε : ℝ} (he : 0 < ε) : History a W ε 0 where
  H := a.G
  cont := a.cert.budget.cont.mono (horizon_sub w)
  cost := (horizon_bound a).trans (floor_le w _)
  guard _ _ := le_rfl
  residual x hx le := by
    have := a.cert.upper x (horizon_sub w hx)
    rw [pow_zero, one_mul]
    linarith

theorem extend_history {a b : Sample w} {W ε : ℝ} {n : ℕ}
    (j : History a W ε n) (step : Moves a b) (cheap : Cheap a W ε) :
    Nonempty (History b W ε (n+1)) := by
  obtain ⟨ξ,s,rel⟩ := step
  have c : ContinuousOn (fun x => a.G (ξ x)) (Horizon w) :=
    a.cert.budget.cont.comp s.cont s.into
  have d := b.cert.budget.cont.mono (horizon_sub w)
  refine ⟨⟨fun x => j.H x + a.G (ξ x) + b.G x, (j.cont.add c).add d, ?_, ?_, ?_⟩⟩
  · have rr : w.r-w.c ≤ w.r := by linarith [w.width]
    have t : [[w.r-w.c, w.r]] ⊆ Horizon w := by rw [uIcc_of_le rr]; exact Subset.rfl
    have i := (j.cont.mono t).intervalIntegrable (μ := volume)
    have s₀ := (c.mono t).intervalIntegrable (μ := volume)
    have d₀ := (d.mono t).intervalIntegrable (μ := volume)
    have sb := a.cert.budget.bound _ _ (by linarith [w.space,w.width]) rr le_rfl _ s
    rw [intervalIntegral.integral_add (i.add s₀) d₀, intervalIntegral.integral_add i s₀]
    refine (add_le_add (add_le_add j.cost sb) (horizon_bound b)).trans ?_
    unfold plan
    push_cast
    exact le_of_eq (by ring)
  · intro x hx
    dsimp only
    linarith [a.cert.budget.pos x (horizon_sub w hx), j.guard x hx,
      a.cert.budget.pos _ (s.into hx)]
  · intro x hx val
    dsimp only at val
    have p := a.cert.budget.pos _ (s.into hx)
    have q := b.cert.budget.pos x (horizon_sub w hx)
    have t := a.cert.budget.pos x (horizon_sub w hx)
    have hi := j.guard x hx
    obtain ⟨le, eq⟩ := rel x hx
    have cmp := cheap _ (s.into hx) _ (horizon_sub w hx) le (by linarith) (by linarith)
    have pos := intervalIntegral.integral_nonneg (μ := volume) (f := fun y => clip (a.g y))
      le (fun _ _ => clip_nonneg _)
    rw [pow_succ]
    linarith [j.residual x hx (by linarith)]

theorem right_endpoint {a : Sample w} {ε : ℝ} {n : ℕ}
    (j : History a (threshold w n) ε n) : ∃ x ∈ Horizon w,
    a.G x ≤ threshold w n ∧ a.u x ≤ (1/2 : ℝ)^n * threshold w n + ε := by
  obtain ⟨x,hx,le⟩ := below_average (by linarith [w.width] : w.r-w.c < w.r) j.cont j.cost
  rw [sub_sub_cancel] at le
  exact ⟨x, hx, (j.guard x hx).trans le, j.residual x hx le⟩

end SlopeSelection

#print axioms SlopeSelection.horizon_bound
#print axioms SlopeSelection.extend_history
#print axioms SlopeSelection.right_endpoint
