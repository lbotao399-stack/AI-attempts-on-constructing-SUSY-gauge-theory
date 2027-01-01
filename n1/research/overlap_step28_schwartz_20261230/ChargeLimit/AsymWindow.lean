import ChargeLimit.AsymDistance

/-! Combine the local Haar representation and inverse metric estimate independently of the cost and its minimizer. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Asymptotic

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

structure Window (E : Type) [Fintype E] where
  a : ℝ
  pos : 0 < a
  d : ℝ
  small : 0 < d
  w : Space E → ℝ
  cont : ContinuousOn w (closedBall 0 a)
  live : 0 < w 0
  law_eq : ∀ f : Links E → ℝ, Continuous f → (∀ x, f x ≠ 0 → dist x 1 ≤ d) →
    (∫ x, f x ∂law E) = ∫ u in closedBall (0:Space E) a, w u * f (put u)
  J : ℝ
  large : 0 < J
  bound : ∀ u ∈ closedBall (0:Space E) a, dist (put u) 1 ≤ d →
    size u ≤ J * Gibbs.distSq (put u) 1

lemma window (E : Type) [Fintype E] : Nonempty (Window E) := by
  obtain ⟨a,d,ha,hd,w,hc,hp,hr,hl⟩ := LocalHaar.coordinate_law E
  obtain ⟨b,J,hb,hj,he⟩ := read_bound
  refine ⟨⟨a,ha,min b d,lt_min hb hd,w,hc,hp,?_,J,hj,?_⟩⟩
  · intro f hf h
    have hs := hl 1 f hf fun x hx =>
      mem_closedBall.mpr ((h x (by simpa using hx)).trans (min_le_right _ _))
    simpa only [one_mul] using hs
  · intro u hu hv
    have h := he _ (hv.trans (min_le_left _ _))
    rwa [hr u hu] at h

end ChargeLimit.Asymptotic
