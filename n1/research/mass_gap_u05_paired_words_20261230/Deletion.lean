import PairedWords.Adjustment

/-! Expand the recentered reflected product in the actual noncommutative observable algebra. -/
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

def packet (p q : Word) :=
  ((doubled D μ p q).map (liftField D i N μ)).prod

theorem packet_eq (p q : Word) :
    packet D i N μ p q =
      chain true (liftField D i N μ ∘ reflM D.θ μ) p * chain false (liftField D i N μ) q := by
  simp only [packet,doubled,reflW,List.map_append,List.prod_append,List.map_reverse,
    List.map_map,chain,ite_true,Bool.false_eq_true,ite_false]

theorem packet_good (p q : Word) :
    packet D i N μ p q ∈ Good (tr.size i N) := by
  refine good_list _ ?_
  intro x hx
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  exact lift_good D i N μ r

theorem polynomial (z : ScalarMap) {p q : Word} (C : Cuts p) (B : Cuts q) :
    packet (resetScalar D z) i N μ p q =
      ∑ u, ∑ v, (weight (changeOn D i N μ z ∘ reflM D.θ μ) (C.omitList u) *
        weight (changeOn D i N μ z) (B.omitList v)) • packet D i N μ (C.keep u) (B.keep v) := by
  have e : liftField (resetScalar D z) i N μ ∘ reflM D.θ μ =
      subtract (liftField D i N μ ∘ reflM D.θ μ) (changeOn D i N μ z ∘ reflM D.θ μ) := by
    rw [adjusted_field]
    rfl
  rw [packet_eq,show (resetScalar D z).θ = D.θ from rfl,e,adjusted_field,C.expand,B.expand]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm,packet_eq]
  rw [Finset.sum_comm]

#print axioms PairedWords.packet
#print axioms PairedWords.packet_eq
#print axioms PairedWords.packet_good
#print axioms PairedWords.polynomial

end PairedWords
end
