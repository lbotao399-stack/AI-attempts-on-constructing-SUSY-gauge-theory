import ChargeLimit.JointLaw.Loop

/-! A reflected and translated *upper comparison* keeps the Wilson cost and realizes even displacements of any chosen fine site. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}

lemma mirror_action (U : GaugeField (N*2)) : action (mirror U) = action U := by
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  rw [← Tree.wilson,← Tree.wilson,← Forest.actual,← Forest.actual]
  change (∑ i, ∑ j, ∑ x, chord (plaquette (mirror U) x i j)^2) =
    ∑ i, ∑ j, ∑ x, chord (plaquette U x i j)^2
  simp only [plane_sum]

def reframe (σ : Equiv.Perm (Fin 4)) (y : Paper.Lattice N) (V : GaugeField N) :=
  mirror (frame σ (y + unitStep (σ 0)) V)

lemma law (σ : Equiv.Perm (Fin 4)) (y : Paper.Lattice N) :
    MeasurePreserving (reframe σ y) (gaugeMeasure N) (gaugeMeasure N) :=
  (mirror_law N).comp (Plaquettes.frame_preserving _ _)

lemma reframe_cont (σ : Equiv.Perm (Fin 4)) (y : Paper.Lattice N) :
    Continuous (reframe σ y) := (mirror_cont N).comp (Plaquettes.frame_cont _ _)

lemma reframe_action (σ : Equiv.Perm (Fin 4)) (y : Paper.Lattice (N*2)) (U : GaugeField (N*2)) :
    action (reframe σ y U) = action U := by rw [reframe,mirror_action,Plaquettes.frame_action]

end ChargeLimit.JointLaw
