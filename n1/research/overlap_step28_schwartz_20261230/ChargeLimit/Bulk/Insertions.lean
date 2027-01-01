import ChargeLimit.Bulk.Piece

/-! Action localization for arbitrary words, with their actual vacuum normalization and no division at individual fields. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}
open ChargeLimit.Finite Ordered
open Contact (weighted)
open scoped SchwartzMap
variable {k : ℕ} {O : GaugeField (N*2) → Grassmann N}

def kept (H : Estimates c) (β q : ℝ) (O : GaugeField (N*2) → Grassmann N) :=
  piece β c (outside H N β q)ᶜ O

theorem source_tail (H : Estimates c) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (q : ℝ) (hi : Integrable (weighted β c O) (gaugeMeasure (N*2))) (hv : 0 ≤ b)
    (h : ∀ U, wilsonWeight β c U ≠ 0 → Minor.Cover (O U) b) :
    ‖Paper.expectation β c O - kept H β q O‖ ≤ Real.exp (-q) * b := by
  rw [kept,split β hc (measurable_outside _ _ _ _) hi]
  refine (piece_le β hc _ h).trans ((div_le_iff₀ (Minor.comparison N β hc).1).mpr ?_)
  rw [mul_right_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (tail H N hc hb q) hv

theorem words (H : Estimates c) (hc : IsCutoff c) (hb : 2*H.threshold ≤ β)
    (q : ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    ‖Paper.expectation β c (letters Z l x) - kept H β q (letters Z l x)‖ ≤
      Real.exp (-q) * Minor.total Z l :=
  source_tail H hc hb q (Contact.smooth_integrable β hc (LatticeWard.smooth_letters _ _ _))
    (Minor.total_nonneg Z l) (fun _ hu => Minor.words_cover hc hu Z l x)

end ChargeLimit.Bulk
