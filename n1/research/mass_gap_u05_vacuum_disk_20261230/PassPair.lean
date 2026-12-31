import SeaDisk.EraseOrder

/-! An elementary bilinear passes a letter through two transpositions under arbitrary remaining factors. -/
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

omit [NeZero n] in
theorem Erased.sum {I : Type} {F : I → Obs n} {s : Finset I}
    (h : ∀ i ∈ s, Erased (F i)) : Erased (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).plus
      (ih (fun j t => h _ (Finset.mem_insert_of_mem t)))

omit [NeZero n] in
theorem Erased.bilinear (h : Erased X) : Erased (SeaDisk.bilinear n * X) := by
  simp only [SeaDisk.bilinear,rawPair,LatticeGap.row,Finset.mul_sum,mul_smul_comm,Finset.sum_mul,
    smul_mul_assoc,mul_assoc]
  exact .scale _ (.sum fun _ _ => .sum fun _ _ => .scale _ ((h.front _).front _))

omit [NeZero n] in
theorem pass_two (i j k : Slot n) (X : Obs n) :
    Erased (letter i * letter j * (letter k * X) - letter k * (letter i * letter j * X)) := by
  have t := ((Erased.pair j k X).front i).sub (Erased.pair i k (letter j*X))
  rw [crossed,crossed,mul_add] at t
  rw [mul_assoc,mul_assoc (letter i)]
  rw [add_comm (letter i * (letter k * (letter j * X))) (letter k * _),add_sub_add_right_eq_sub] at t
  exact t

omit [NeZero n] in
theorem pass_letter (i : Slot n) (X : Obs n) :
    Erased (bilinear n * (letter i * X) - letter i * (bilinear n * X)) := by
  simp only [bilinear,rawPair,LatticeGap.row,Finset.mul_sum,mul_smul_comm,Finset.sum_mul,
    smul_mul_assoc,← smul_sub,← Finset.sum_sub_distrib]
  exact .scale _ (.sum fun _ _ => .sum fun _ _ => .scale _ (pass_two _ _ _ _))

#print axioms SeaDisk.Erased.sum
#print axioms SeaDisk.Erased.bilinear
#print axioms SeaDisk.pass_two
#print axioms SeaDisk.pass_letter

end SeaDisk
end
