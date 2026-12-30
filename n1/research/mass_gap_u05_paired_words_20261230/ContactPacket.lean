import PairedWords.Unordered

/-! For a fixed strict doubled word the actual ordered mark polynomial equals the one contact ordering of its entire coefficient. -/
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

def fieldProduct (D : Notes tr) (i N : ℕ) (μ : Fin 4) (w : Word) (U : Config (tr.size i N)) :=
  (w.map (fun p => beforeOrder D i N μ p U)).prod

theorem order_word (D : Notes tr) (μ : Fin 4) (hd : 0 < δ) (hw : Inside tr i δ w)
    (hp : w.Pairwise (Sep δ)) (h : ∀ p ∈ w, p.1 ∈ Label.dim d)
    (hs : Small tr N d δ) (hv : ‖delta tr μ N‖ ≤ δ/8) (U : Config (tr.size i N)) :
    order (fieldProduct D i N μ w U) = (w.map fun p => liftField D i N μ p U).prod := by
  let s := fun p : Mark => stencil tr i N (shiftT (delta tr μ N) p.2) d
  have hm : w.Pairwise (fun p q => Disjoint (s p) (s q)) := by
    exact hp.imp_of_mem fun {a b} ha hb he => stencil_disjoint hd hw ha hb he hs hv
  rw [fieldProduct,split_order (fun j hj => beforeOrder_slots D i N μ (h j hj) U) hm]
  simp only [mark_again]

theorem order_packet (D : Notes tr) (hd : 0 < δ)
    (hp : Strict tr i μ δ G w) (hq : Strict tr i μ δ G w') :
    ∀ᶠ N in atTop, ∀ U, packet D i N μ w w' U =
      order (fieldProduct D i N μ (doubled D μ w w') U) := by
  obtain ⟨d,h⟩ := word_dimension (doubled D μ w w')
  filter_upwards [fine_mesh tr i d μ hd] with N hn U
  rw [order_word D μ hd (doubled_inside hp hq) (doubled_separated hd hp hq) h hn.2.1 hn.2.2]
  simp only [packet,Pi.list_prod_apply,List.map_map]
  rfl

#print axioms PairedWords.fieldProduct
#print axioms PairedWords.order_word
#print axioms PairedWords.order_packet

end PairedWords
end
