import OddVacuum.FixedProbe
import BoundaryWords.PairAtSite

/-! The original charge matrix has exactly one partner in each row, at the same site and colour. This saves one complete volume factor in a probe estimate. -/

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

open LatticeDag.Exchange
open XuGap.Sprint01

variable {n : ℕ} [NeZero n]

def mate (x : Slot n) : Slot n :=
  (x.1, ![(1:Fin 4),0,3,2] x.2.1, x.2.2)

def phase (x : Slot n) : ℂ := ![(-1:ℂ),1,1,-1] x.2.1

omit [NeZero n] in
theorem phase_norm (x : Slot n) : ‖phase x‖ = 1 := by
  rcases x with ⟨a,i,b⟩
  fin_cases i <;> norm_num [phase]

omit [NeZero n] in
theorem same_sign (x : Slot n) : signAt (mate x) = signAt x := by
  rcases x with ⟨a,i,b⟩
  fin_cases i <;> rfl

omit [NeZero n] in
theorem row_shape (x : Slot n) : rawPair x = phase x • mon [x,mate x] := by
  rcases x with ⟨a,i,b⟩
  rw [rawPair,charge_site,XuGap.OriginalMeasure.charge_entries]
  fin_cases i <;> norm_num [phase,mate,bareField,Fin.sum_univ_succ,mon]
  rfl

theorem minus_pair (x : Slot n) :
    twist n Complex.I (mon [x,mate x]) = -mon [x,mate x] := by
  rw [mon_cons,mon_cons,mon_nil,mul_one,map_mul,twist_letter,twist_letter,same_sign,
    smul_mul_assoc,mul_smul_comm,smul_smul]
  have a : Complex.I ^ signAt x * Complex.I ^ signAt x = -1 := by
    unfold signAt
    split <;> norm_num [Complex.I_mul_I,Complex.inv_I]
  rw [a,neg_one_smul]

end OddVacuum

#print axioms OddVacuum.phase_norm
#print axioms OddVacuum.same_sign
#print axioms OddVacuum.row_shape
#print axioms OddVacuum.minus_pair
