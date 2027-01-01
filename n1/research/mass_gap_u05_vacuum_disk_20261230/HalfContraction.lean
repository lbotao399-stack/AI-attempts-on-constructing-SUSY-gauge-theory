import SeaDisk.Outside

/-! The two contractions inside a charge pair supply one scalar per spin-color pair, with a correction for the occupied powers. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y Z : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}

theorem open_pair (i : Slot n) (k : ℕ) :
    order (rawPair i * bilinear n^k) = letter i * oneLeg i k - contracted n k +
      order (leg i * leftCut (contact i) (bilinear n^k)) := by
  change order (letter i * leg i * bilinear n^k) = _
  rw [mul_assoc,letter,order_left,cut_leg,if_pos rfl,map_sub,oneLeg,contracted]
  abel

theorem expand_pair (n : ℕ) [NeZero n] (k : ℕ) :
    contracted n (k+1) = outside n k - (pairCount n:ℂ) • contracted n k + insideCut n k := by
  have b : contracted n (k+1) = (2:ℂ)⁻¹ • ∑ i, order (rawPair i * bilinear n^k) := by
    rw [contracted,pow_succ',bilinear,smul_mul_assoc,Finset.sum_mul,map_smul,map_sum]
  rw [b]
  simp only [open_pair,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,ThermalWords.slots,← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_mul,Nat.cast_ofNat,
    outside,insideCut]
  module

theorem outside_identity (n : ℕ) [NeZero n] (k : ℕ) :
    Related (outside n k) (contracted n (k+1) + ((pairCount n:ℂ)-k) • contracted n k) := by
  have a := (inside_step n k).symm
  rw [Related] at a
  rw [Related,expand_pair,sub_smul]
  convert a using 1
  abel

#print axioms SeaDisk.open_pair
#print axioms SeaDisk.expand_pair
#print axioms SeaDisk.outside_identity

end SeaDisk
end
