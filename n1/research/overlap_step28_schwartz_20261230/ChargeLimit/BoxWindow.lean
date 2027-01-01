import ChargeLimit.BoxGeometry

/-! A common, quantitative choice of the windows in the fixed-dimensional Laplace theorem. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Asymptotic (Window)
variable {C : Constants} {G : Geometry} {D : Window E}

structure Fits (G : Geometry) (ρ : ℝ) (D : Window E) : Prop where
  rate : D.J = G.J
  radius : D.d = G.b * ρ
  small : D.a ≤ 1
  jac : ∀ u, D.w u = D.w 0 * LocalHaar.cosines u
  near : ∀ u ∈ D.U, dist (put u) 1 ≤ D.d → ‖u‖ ≤ ρ
  plateau : ∀ u : Space E, ‖u‖ ≤ G.p * ρ → u ∈ D.U ∧ D.cut (put u) = 1

theorem windows (G : Geometry) (E : Type) [Fintype E] (hr : 0 < ρ) (hs : ρ ≤ 1) :
    ∃ D : Window E, Fits G ρ D := by
  obtain ⟨j,hj,read,law_on⟩ := G.W.law_on E
  let w (u : Space E) := j * LocalHaar.cosines u
  have he : w 0 = j := by simp [w,LocalHaar.cosines]
  have law' (f : Links E → ℝ) (hf : Continuous f)
      (h : ∀ y, f y ≠ 0 → dist y 1 ≤ G.b*ρ) :
      (∫ x, f x ∂law E) = ∫ u in closedBall (0:Space E) G.W.a, w u * f (put u) := by
    have hh := law_on 1 f hf fun y hy => mem_closedBall.mpr
      (((h y (by simpa using hy)).trans (mul_le_of_le_one_right G.pos.le hs)).trans G.le)
    rw [hh,← integral_const_mul]
    simp only [one_mul,w,mul_assoc]
  have bound (u : Space E) (hu : u ∈ closedBall (0:Space E) G.W.a)
      (hx : dist (put u) 1 ≤ G.b*ρ) :
      ‖u‖ ≤ ρ ∧ Asymptotic.size u ≤ G.J * Gibbs.distSq (put u) 1 := by
    have hh := G.edge _ ρ hr hs hx
    rwa [read u hu] at hh
  let D : Window E := ⟨G.W.a,G.W.pos,G.b*ρ,mul_pos G.pos hr,w,
    (continuous_const.mul (LocalHaar.cosines_cont E)).continuousOn,he.symm ▸ hj,
    law',G.J,G.large,fun u hu hx => (bound u hu hx).2⟩
  refine ⟨D,rfl,rfl,G.W.small,?_,fun u hu hx => (bound u hu hx).1,?_⟩
  · intro u
    change w u = w 0 * _
    rw [he]
  intro u hu
  obtain ⟨h₁,h₂⟩ := G.inner u ρ hr hs hu
  exact ⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact h₁),D.plateau h₂⟩

end ChargeLimit.Saddle
