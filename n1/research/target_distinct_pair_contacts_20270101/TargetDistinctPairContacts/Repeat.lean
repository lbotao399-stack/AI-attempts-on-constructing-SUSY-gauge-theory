import TargetDistinctPairContacts.Physical

/-! A repeated complete pair has a strictly negative centered square. Keep its scalar and linear contributions separately. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetLocalPairMass
variable (β : ℝ) (hc : IsCutoff c)
theorem mark_one (i : Slot N) : mark i 1 = letter i - 1 := by
  simp [mark]

theorem repeat_word (i : Slot N) :
    mark i 1 * mark i 1 = -1 - (2 : ℂ) • mark i 1 := by
  rw [mark_one, sub_mul,mul_sub,one_mul,mul_one,letter_nil]
  module

def first (i : Slot N) : ℝ := (read N β c hc (mark i 1)).re

theorem first_nonneg (i : Slot N) : 0 ≤ first β hc i := (Complex.nonneg_iff.mp (each β hc i)).1

theorem repeat_read (i : Slot N) :
    (read N β c hc (mark i 1 * mark i 1)).re = -1 - 2 * first β hc i := by
  rw [repeat_word,map_sub,map_neg,unit_read,map_smul,smul_eq_mul]
  simp [first,Complex.mul_re]

theorem repeat_negative (i : Slot N) :
    (read N β c hc (mark i 1 * mark i 1)).re ≤ -1 := by
  rw [repeat_read]
  linarith [first_nonneg β hc i]

def edge (i j : Slot N) : ℝ :=
  if i = j then 0 else (read N β c hc (mark i 1 * mark j 1)).re

theorem edge_nonneg (i j : Slot N) : 0 ≤ edge β hc i j := by
  unfold edge
  split
  next => exact le_rfl
  next g => exact (Complex.nonneg_iff.mp (apart β hc g)).1

theorem pair_debit (i j : Slot N) :
    (read N β c hc (mark i 1 * mark j 1)).re =
      edge β hc i j - if i = j then 1 + 2 * first β hc i else 0 := by
  by_cases e : i = j
  · subst j
    simp [edge,repeat_read]
    ring
  · simp [edge,e]

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.mark_one
#print axioms TargetDistinctPairContacts.repeat_word
#print axioms TargetDistinctPairContacts.first
#print axioms TargetDistinctPairContacts.first_nonneg
#print axioms TargetDistinctPairContacts.repeat_read
#print axioms TargetDistinctPairContacts.repeat_negative
#print axioms TargetDistinctPairContacts.edge
#print axioms TargetDistinctPairContacts.edge_nonneg
#print axioms TargetDistinctPairContacts.pair_debit
