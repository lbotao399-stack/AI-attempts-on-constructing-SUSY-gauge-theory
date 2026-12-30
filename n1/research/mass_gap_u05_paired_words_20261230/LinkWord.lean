import PairedWords.LinkSmearing
import PairedWords.ContactPacket

/-! Every multiplication is in the original noncommutative algebra. The label reflection traverses the list backwards. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {tr : Trajectory} {i N d : ℕ} {p q : Mark} {l : Word} {δ : ℝ}
variable {D : Notes tr}
open TwistedVacuum
variable {μ : Fin 4} {G : Set Label} {w w' : Word}
open LatticeDag.Symmetry
variable {V : Label}

def LinkLaws (D : Notes tr) (i N : ℕ) (μ : Fin 4) (w : Word) : Prop :=
  ∀ p ∈ w, covariantAt D i N μ p.1 ∧ GridStar D i N μ p.1

theorem word_link (h : EvenBox (tr.size i N)) (hd : 0 < δ) (hw : Strict tr i μ δ G w)
    (hc : LinkLaws D i N μ w) (U : Config (tr.size i N)) :
    fieldProduct D i N μ (reflW D.θ μ w) U =
      linkStar (μ-1) (fieldProduct D i N μ w (mirror (μ-1) U)) := by
  rw [fieldProduct,fieldProduct,link_list,reflW,← List.map_reverse,← List.map_reverse,
    List.map_map,List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
  have hm := List.mem_reverse.mp hp
  exact mark_link h hd hw hm (hc p hm).1 (hc p hm).2 U

theorem joined_link (h : EvenBox (tr.size i N)) (hd : 0 < δ) (hw : Strict tr i μ δ G w)
    (w' : Word) (hc : LinkLaws D i N μ w) (U : Config (tr.size i N)) :
    fieldProduct D i N μ (doubled D μ w w') U =
      linkStar (μ-1) (fieldProduct D i N μ w (mirror (μ-1) U)) * fieldProduct D i N μ w' U := by
  rw [← word_link h hd hw hc]
  simp only [fieldProduct,doubled,List.map_append,List.prod_append]

#print axioms PairedWords.LinkLaws
#print axioms PairedWords.word_link
#print axioms PairedWords.joined_link

end PairedWords
end
