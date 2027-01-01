import ChargeLimit.Plaquettes.Anti

/-! The upper bound also holds for doubled loops based in any fine parity class. Translate the deterministic packing only. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}
variable {z : SU2} {R : ℝ}

lemma frame_move (x : Paper.Lattice N) (a : Paper.Lattice (N*2)) (U : GaugeField (N*2)) :
    frame (Equiv.refl _) a (move x U) = move x (frame (Equiv.refl _) a U) := by
  change translateGauge a (translateGauge (fineDisplacement x) U) =
    translateGauge (fineDisplacement x) (translateGauge a U)
  rw [← compose,← compose,add_comm]

lemma doubled_pack (y : Paper.Lattice (N*2)) (h : i < j) (U : GaugeField (N*2)) :
    ∑ x, variance 1 true y i j (move x U) ≤ 8 * action U := by
  let a := y - fineSite (0:Paper.Lattice N)
  have he : place (Equiv.refl _) a (fineSite 0) = y := add_sub_cancel _ _
  have hv := pack_large h 0 (frame (Equiv.refl _) a U)
  rw [frame_action,← variance_coarse] at hv
  refine le_trans (le_of_eq ?_) hv
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← frame_move,variance,variance,frame_polygon,he]
  rfl

lemma reversed (y : Paper.Lattice (N*2)) (U : GaugeField (N*2)) (i j : Fin 4) :
    variance 1 true y i j U = variance 1 true y j i U := by
  have hh : doubled U y i j = (doubled U y j i)⁻¹ := by unfold doubled; group
  change chord (doubled U y i j)^2 = chord (doubled U y j i)^2
  rw [hh,Forest.su.inv]

end ChargeLimit.Plaquettes
