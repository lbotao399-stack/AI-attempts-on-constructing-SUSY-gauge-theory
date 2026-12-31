import SeaDisk.CutPowers

/-! A congruence for the manipulations needed inside every ordered Berezin integral. -/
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

def Related (X Y : Obs n) := Erased (X-Y)

omit [NeZero n] in
theorem Related.rfl (X : Obs n) : Related X X := by
  rw [Related,sub_self]
  exact .zero

omit [NeZero n] in
theorem Related.trans (p : Related X Y) (q : Related Y Z) : Related X Z := by
  rw [Related,← sub_add_sub_cancel X Y Z]
  exact Erased.plus p q

omit [NeZero n] in
theorem Related.symm (p : Related X Y) : Related Y X := by
  rw [Related,← neg_sub]
  exact Erased.neg p

omit [NeZero n] in
theorem Related.smul (p : Related X Y) (c : ℂ) : Related (c • X) (c • Y) := by
  rw [Related,← smul_sub]
  exact Erased.scale c p

omit [NeZero n] in
theorem Related.front (p : Related X Y) (i : Slot n) :
    Related (letter i*X) (letter i*Y) := by
  rw [Related,← mul_sub]
  exact Erased.front _ p

theorem Related.order (p : Related X Y) : Related (LatticeDag.Ordered.order X)
    (LatticeDag.Ordered.order Y) := by
  rw [Related,← map_sub]
  exact Erased.ordered p

omit [NeZero n] in
theorem Related.sum {I : Type} [Fintype I] {F G : I → Obs n} (h : ∀ i, Related (F i) (G i)) :
    Related (∑ i, F i) (∑ i, G i) := by
  rw [Related,← Finset.sum_sub_distrib]
  exact .sum fun i _ => h i

theorem Related.read (p : Related X Y) (U : Config n) (Z : Obs n) :
    berezin U 0 (Z * X) = berezin U 0 (Z * Y) := by
  have h := (Erased.null p) (majoranaMatrix U 0) Z 1
  rw [mul_one,mul_sub,map_sub] at h
  exact sub_eq_zero.mp h

#print axioms SeaDisk.Related
#print axioms SeaDisk.Related.rfl
#print axioms SeaDisk.Related.trans
#print axioms SeaDisk.Related.symm
#print axioms SeaDisk.Related.smul
#print axioms SeaDisk.Related.front
#print axioms SeaDisk.Related.order
#print axioms SeaDisk.Related.sum
#print axioms SeaDisk.Related.read

end SeaDisk
end
