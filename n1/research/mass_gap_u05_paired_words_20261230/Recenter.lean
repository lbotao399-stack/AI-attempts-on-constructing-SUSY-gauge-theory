import PairedWords.Deletion

/-! Carry the two deletion sums through the true integrated Berezin reading, with no normalization of a sector. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
open scoped ComplexConjugate
variable (D : Notes tr) (i N : ℕ) (μ : Fin 4)

def pairRead (p q : Word) := wordO D.R D.z i N (shiftList (delta tr μ N) (doubled D μ p q))

theorem read_packet (p q : Word) :
    pairRead D i N μ p q = expect (tr.β i N) 0 (packet D i N μ p q) :=
  by
    rw [pairRead,field_word,shiftList,List.map_map]
    rfl

theorem adjusted_read (z : ScalarMap) {p q : Word} (C : Cuts p) (B : Cuts q) :
    pairRead (resetScalar D z) i N μ p q =
      ∑ u, ∑ v, (weight (changeOn D i N μ z ∘ reflM D.θ μ) (C.omitList u) *
        weight (changeOn D i N μ z) (B.omitList v)) * pairRead D i N μ (C.keep u) (B.keep v) := by
  let G := Good (tr.size i N)
  let R (u : Fin C.count) (v : Fin B.count) := (weight
    (changeOn D i N μ z ∘ reflM D.θ μ) (C.omitList u) * weight (changeOn D i N μ z) (B.omitList v)) •
      packet D i N μ (C.keep u) (B.keep v)
  have h (u v) : R u v ∈ G := G.smul_mem _ (packet_good D i N μ _ _)
  rw [read_packet,polynomial D i N μ z C B]
  rw [expect_sum _ _ _ (fun u => ∑ v, R u v) (fun u => G.sum_mem (fun v _ => h u v))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [expect_sum _ _ _ (R u) (h u)]
  simp only [R,expect_smul,read_packet]

#print axioms PairedWords.pairRead
#print axioms PairedWords.read_packet
#print axioms PairedWords.adjusted_read

end PairedWords
end
