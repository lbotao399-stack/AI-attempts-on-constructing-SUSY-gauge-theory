import SlopeSelection.Tail

/-! Extend SlopeSelection.extend_history with a shift error. The two half tolerances add before the contraction by two. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open SlopeSelection

namespace PressureRatio

open Metric Recon.Moment
open scoped Interval

variable {w : Window}

def Step (a b : Sample w) (δ : ℝ) : Prop :=
  ∃ ξ, Stretch w.l w.r w.k (w.r-w.c) w.r ξ ∧
    ∀ x ∈ Horizon w, ξ x ≤ x ∧ 2*b.u x ≤ a.u (ξ x) + δ

theorem absorb {a b : Sample w} {W ε : ℝ} {n : ℕ}
    (j : History a W ε n) (step : Step a b (ε/2)) (cheap : Cheap a W (ε/2)) :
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

end PressureRatio

#print axioms PressureRatio.absorb
