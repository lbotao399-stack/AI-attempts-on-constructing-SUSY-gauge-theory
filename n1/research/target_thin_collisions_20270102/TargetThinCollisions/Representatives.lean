import TargetThinSinglets.Application

/-! The occupied sublists in one native stratum are canonical representatives of permutations. -/

namespace TargetThinCollisions
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem fixed_filter {S : Type*} {a b : List S} (h : a.Sublist b) (hb : b.Nodup) :
    b.filter (fun x => decide (x ∈ a)) = a := by
  have f := h.filter (fun x => decide (x ∈ a))
  rw [List.filter_eq_self.mpr (show ∀ x ∈ a, decide (x ∈ a) = true from
    fun _ hx => decide_eq_true hx)] at f
  refine (f.eq_of_length (List.Perm.length_eq ?_)).symm
  refine (List.perm_ext_iff_of_nodup (hb.sublist h) (hb.sublist List.filter_sublist)).mpr ?_
  intro x
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨fun hx => ⟨h.subset hx,hx⟩,And.right⟩

theorem unique_word {a b : List (Slot N)} (ha : a ∈ stratum N j)
    (hb : b ∈ stratum N j) (he : a.Perm b) : a = b := by
  have x := fixed_filter (subsequence (mem_filter.mp ha).1) (TargetOccupationCoefficients.unique N)
  have y := fixed_filter (subsequence (mem_filter.mp hb).1) (TargetOccupationCoefficients.unique N)
  refine x.symm.trans (Eq.trans ?_ y)
  congr 1
  funext q
  by_cases g : q ∈ a
  · simp [g,he.mem_iff.mp g]
  · simp [g,mt he.mem_iff.mpr g]

def permutations (a : List (Slot N)) : Finset (List (Slot N)) :=
  a.permutations.toFinset

theorem separate_perms (N : ℕ+) (j : ℕ) :
    (↑(stratum N j) : Set (List (Slot N))).PairwiseDisjoint (permutations (N := N)) := by
  intro a ha b hb h
  refine Finset.disjoint_left.mpr fun r x y => h (unique_word ha hb ?_)
  exact (List.mem_permutations.mp (List.mem_toFinset.mp x)).symm.trans
    (List.mem_permutations.mp (List.mem_toFinset.mp y))

end
end TargetThinCollisions

#print axioms TargetThinCollisions.fixed_filter
#print axioms TargetThinCollisions.unique_word
#print axioms TargetThinCollisions.permutations
#print axioms TargetThinCollisions.separate_perms
