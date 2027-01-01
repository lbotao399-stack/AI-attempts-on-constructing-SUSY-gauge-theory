import ChargeLimit.ChartSeed
import ChargeLimit.ChartWeight
import ChargeLimit.ChartMinimum

/-! Simultaneous coercivity and strict convexity for the classical and cutoff charts with all constants chosen before the volume. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

theorem uniform (hc : IsCutoff c) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 ≤ C ∧
    ∀ (N : ℕ+) (s : ℝ), |s| ≤ δ → ∀ X : Field N, ‖X‖ ≤ δ →
      ContDiffAt ℝ 2 (action c s) X ∧
      (∀ p : Face N, 0 < c (Force.loop p (field X))) ∧
      (∀ Y : Field N, Free Y →
        sq Y / 128 ≤ diag (action c s) X Y ∧ diag (action c s) X Y ≤ C * sq Y) ∧
      (∀ Y : Field N, ‖Y‖ ≤ δ → Free (Y-X) →
        fderiv ℝ (action c s) X (Y-X) + sq (Y-X)/256 ≤ action c s Y - action c s X) := by
  obtain ⟨L⟩ := bounds hc
  exact ⟨L.radius,L.C,L.pos,L.C_large,fun _ _ hs _ hx =>
    ⟨(L.ready hs hx).smooth,L.positive hs hx,fun _ hy => L.coercive hs hx hy,
      fun _ hy hd => L.quadratic hs hy hx hd⟩⟩

variable {A : Tree.Links N} {X Y : Field N}

theorem Bounds.maximum (L : Bounds c) (hb : 0 < β) (hs : |4/β| ≤ L.radius)
    (hx : ‖X‖ ≤ L.radius) (hy : ‖Y‖ ≤ L.radius)
    (ha : Fiber A X) (hd : Fiber A Y) (he : grad c (4/β) X = 0) :
    Real.log (wilsonWeight β c (field Y)) + β * sq (Y-X) / 1024 ≤
      Real.log (wilsonWeight β c (field X)) := by
  have h := L.minimum hs hy hx (hd.sub ha) he
  rw [(L.weight hb hs hx).2,(L.weight hb hs hy).2] at h
  field_simp at h
  linarith

end ChargeLimit.Chart
