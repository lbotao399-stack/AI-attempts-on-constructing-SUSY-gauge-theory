import ChargeLimit.CoordinateSuppression

/-! For small total coarse distance both global extrema on the complete two-link fiber have a single rooted representative. The gap and threshold are volume-independent. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open Force (chord)
open Forest (linkSq)
variable {V : GaugeField N} {U : GaugeField (N*2)}

open Optimum (Minimizes Maximizes)

theorem global_extrema (hc : IsCutoff c) :
    ∃ ε D b : ℝ, 0 < ε ∧ 0 < D ∧ 0 < b ∧ ∀ (N : ℕ+) (V : GaugeField N),
      linkSq chord V < ε →
      (∃ R : GaugeField (N*2), Forest.Fixed R ∧ Minimizes V R ∧
        ∀ U, fermionLinks U = V →
          (Minimizes V U ↔ Forest.reduce U = R) ∧
          distance (Forest.reduce U) R ≤ D * (Tree.wilson U - Tree.wilson R)) ∧
      (∀ β : ℝ, b ≤ β → ∃ R : GaugeField (N*2),
        Forest.Fixed R ∧ Maximizes β c V R ∧ 0 < wilsonWeight β c R ∧
        ∀ U, fermionLinks U = V →
          (Maximizes β c V U ↔ Forest.reduce U = R) ∧
          wilsonWeight β c U ≤ wilsonWeight β c R *
            Real.exp (-(β/(4*D)) * distance (Forest.reduce U) R)) := by
  obtain ⟨L⟩ := bounds hc
  obtain ⟨T⟩ := control L
  obtain ⟨K⟩ := Force.collar hc
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((large L K).and (eventually_gt_atTop 0))
  refine ⟨T.radius,T.constant,b,T.radius_pos,T.constant_pos,(hb b le_rfl).2,?_⟩
  intro N V h
  constructor
  · exact ⟨_,T.fixed (classical L) h,T.minimizes h,fun _ hp =>
      ⟨T.minimizes_iff h hp,T.gap (classical L) h hp trivial⟩⟩
  intro β hβ
  obtain ⟨hl,hs⟩ := (hb β hβ).1
  exact ⟨_,T.fixed (weighted L hl hs) h,T.maximizes hl hs h,T.hot hl hs h,fun _ hp =>
    ⟨T.maximizes_iff hl hs h hp,T.gaussian hl hs h hp⟩⟩

end Coordinates

end ChargeLimit.Chart
