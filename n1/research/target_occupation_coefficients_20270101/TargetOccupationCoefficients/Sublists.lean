import TargetDistinctPairContacts.Final

/-! The ordered subsets of any enumeration. No extra factorial, and no permutation of a Grassmann product. -/

namespace TargetOccupationCoefficients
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
open TargetDistinctPairContacts
open Polynomial
def orderedSets (l : List (Slot N)) : Finset (List (Slot N)) := l.sublists.toFinset

theorem subsequence {l r : List (Slot N)} (h : r ∈ orderedSets l) :
    r.Sublist l := List.mem_sublists.mp (List.mem_toFinset.mp h)

theorem sub_nodup {l r : List (Slot N)} (hl : l.Nodup) (h : r ∈ orderedSets l) :
    r.Nodup := hl.sublist (subsequence h)

private theorem step_sum {α R : Type} [AddCommMonoid R] (q : α)
    (s : List (List α)) (f : List α → R) :
    (((s.flatMap fun a => [a, q::a]).map f)).sum =
      (s.map f).sum + (s.map (fun a => f (q::a))).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons,ih]; ac_rfl

theorem insert_sum {R : Type} [AddCommMonoid R] (q : Slot N) (l : List (Slot N))
    (hl : (q::l).Nodup) (f : List (Slot N) → R) :
    ∑ a ∈ orderedSets (q::l), f a =
      ∑ a ∈ orderedSets l, f a + ∑ a ∈ orderedSets l, f (q::a) := by
  unfold orderedSets
  rw [List.sum_toFinset f (List.nodup_sublists.mpr hl),
    List.sum_toFinset f (List.nodup_sublists.mpr hl.of_cons),
    List.sum_toFinset (fun a => f (q::a)) (List.nodup_sublists.mpr hl.of_cons),
    List.sublists_cons]
  exact step_sum q l.sublists f

def roster (N : ℕ+) : List (Slot N) := Finset.univ.toList

theorem unique (N : ℕ+) : (roster N).Nodup := Finset.nodup_toList _

theorem complete (i : Slot N) : i ∈ roster N := Finset.mem_toList.mpr (Finset.mem_univ i)

theorem twice (N : ℕ+) :
    Fintype.card (Component N) = (roster N).length * 2 := by
  rw [← Fintype.card_congr (pairs N), Fintype.card_prod,Fintype.card_bool,
    roster,Finset.length_toList,Finset.card_univ]

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.orderedSets
#print axioms TargetOccupationCoefficients.subsequence
#print axioms TargetOccupationCoefficients.sub_nodup
#print axioms TargetOccupationCoefficients.insert_sum
#print axioms TargetOccupationCoefficients.roster
#print axioms TargetOccupationCoefficients.unique
#print axioms TargetOccupationCoefficients.complete
#print axioms TargetOccupationCoefficients.twice
