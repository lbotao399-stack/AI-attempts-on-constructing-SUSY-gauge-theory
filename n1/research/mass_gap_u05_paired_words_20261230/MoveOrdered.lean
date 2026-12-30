import PairedWords.MoveOrder
import LatticeMove.Grid
import LatticeDag.Ordered.Mean

/-! Translate the ordered word and its exact finite mean at every lattice spacing. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {k : ℕ}
open LatticeMove

variable (R : Renormalization tr) (i N : ℕ) (d : Fin 4 → ℤ)

theorem move_mean (V : Label) {f : Test}
    (hf : InBox tr i f) (hg : InBox tr i (shiftT (latticeVec tr N d) f)) :
    meanO R i N V (shiftT (latticeVec tr N d) f) = meanO R i N V f := by
  unfold meanO
  conv_rhs => rw [← (LatticeMove.translate d).expect_move]
  congr 1
  funext U
  rw [smear_translate R i N V d (fun x => rfl) hf hg U,order_move]

theorem ordered_translate (z : ℕ → ℕ → Label → Test → ℂ) (w : Word)
    (hf : ∀ p ∈ w, InBox tr i p.2)
    (hg : ∀ p ∈ w, InBox tr i (shiftT (latticeVec tr N d) p.2))
    (hz : ∀ p ∈ w, z i N p.1 (shiftT (latticeVec tr N d) p.2) = z i N p.1 p.2) :
    wordO R z i N (w.map (shiftM (latticeVec tr N d))) = wordO R z i N w := by
  unfold wordO
  conv_rhs => rw [← (LatticeMove.translate d).expect_move]
  congr 1
  funext U
  rw [map_list_prod,List.map_map,List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply,shiftM,map_sub,AlgHom.commutes,hz p hp]
  rw [smear_translate R i N p.1 d (fun x => rfl) (hf p hp) (hg p hp) U,order_move]

theorem corr_translate (w : Word) (hf : ∀ p ∈ w, InBox tr i p.2)
    (hg : ∀ p ∈ w, InBox tr i (shiftT (latticeVec tr N d) p.2)) :
    corrAO R i N (w.map (shiftM (latticeVec tr N d))) = corrAO R i N w :=
  ordered_translate R i N d _ w hf hg (fun p hp => move_mean R i N d _ (hf p hp) (hg p hp))

#print axioms PairedWords.move_mean
#print axioms PairedWords.ordered_translate
#print axioms PairedWords.corr_translate

end PairedWords
end
