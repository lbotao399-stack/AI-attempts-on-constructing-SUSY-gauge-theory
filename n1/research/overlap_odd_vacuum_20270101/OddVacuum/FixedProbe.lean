import OddVacuum.Dimension

/-! One universal gauge-independent probe detects every admissible sign defect through its order. Its expected signal is a normalized original mass derivative. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
namespace OddVacuum

open LatticeDag.Compact

variable {j : ℕ}

set_option maxHeartbeats 700000 in
theorem quadratic_mem (n : ℕ) [NeZero n] : bilinear n ∈ room n 6 := by
  unfold bilinear
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  have e : FreeAlgebra.ι ℂ i ∈ room n 3 := by
    simpa only [Exchange.mon_cons,Exchange.mon_nil,mul_one] using
      (basic (n:=n) (l:=[i]) (a:=3) (by simp))
  change FreeAlgebra.ι ℂ i * LatticeGap.row (charge i) ∈ room n (3+3)
  exact room_mul e (room_row (charge i))

theorem power_mem (n : ℕ) [NeZero n] (j : ℕ) : (bilinear n)^j ∈ room n (6*j) := by
  induction j with
  | zero => rw [pow_zero]; exact room_one _
  | succ j ih =>
    rw [pow_succ,Nat.mul_succ]
    exact room_mul ih (quadratic_mem _)

variable (r : ActualU1FiniteRegulator)

theorem exact_probe (o : Odd j) (U : r.gaugeConfig) :
    exceptional r (fun _ => bilinear r.geometry.n ^ j) U = globalWeight r.beta U j := by
  unfold exceptional
  split
  · rename_i g
    symm
    by_contra h
    obtain ⟨a,l,t⟩ := selected r U h
    obtain ⟨k,hk⟩ := o
    exact (negative_iff r U a).mpr (by omega) g
  · rfl

theorem response (o : Odd j) :
    bad r (fun _ => bilinear r.geometry.n ^ j) = globalMoment r.geometry.n r.beta j := by
  rw [bad, funext (exact_probe r o)]
  rfl

end OddVacuum

#print axioms OddVacuum.quadratic_mem
#print axioms OddVacuum.power_mem
#print axioms OddVacuum.exact_probe
#print axioms OddVacuum.response
