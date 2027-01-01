import SeaDisk.CutOrder

/-! The exterior relations inside the free algebra. The generators include arbitrary tails, so no commutation is asserted for the free product itself. -/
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

abbrev letter (i : Slot n) := FreeAlgebra.ι ℂ i

def crossed (i j : Slot n) (X : Obs n) := letter i * (letter j * X) + letter j * (letter i * X)

inductive Erased {n : ℕ} : Obs n → Prop where
  | zero : Erased 0
  | plus {X Y : Obs n} : Erased X → Erased Y → Erased (X+Y)
  | scale (c : ℂ) {X : Obs n} : Erased X → Erased (c • X)
  | front (i : Slot n) {X : Obs n} : Erased X → Erased (letter i*X)
  | pair (i j : Slot n) (X : Obs n) : Erased (crossed i j X)

omit [NeZero n] in
theorem Erased.neg (h : Erased X) : Erased (-X) := by
  simpa only [neg_smul,one_smul] using h.scale (-1)

omit [NeZero n] in
theorem Erased.sub (h : Erased X) (e : Erased Y) : Erased (X-Y) := by
  rw [sub_eq_add_neg]
  exact h.plus e.neg

theorem Erased.null (h : Erased X) : X ∈ LatticeDag.Exchange.null n := by
  induction h with
  | zero => exact (LatticeDag.Exchange.null n).zero_mem
  | plus _ _ e g => exact (LatticeDag.Exchange.null n).add_mem e g
  | scale c _ e => exact (LatticeDag.Exchange.null n).smul_mem c e
  | front i _ e => exact null_mul_left e _
  | pair i j X =>
    rw [crossed,← mul_assoc,← mul_assoc,← add_mul]
    exact null_mul_right (anti _ _) _

#print axioms SeaDisk.letter
#print axioms SeaDisk.crossed
#print axioms SeaDisk.Erased
#print axioms SeaDisk.Erased.neg
#print axioms SeaDisk.Erased.sub
#print axioms SeaDisk.Erased.null

end SeaDisk
end
