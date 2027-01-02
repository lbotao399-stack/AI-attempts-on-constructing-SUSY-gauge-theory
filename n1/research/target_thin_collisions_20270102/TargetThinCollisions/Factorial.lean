import TargetThinCollisions.Representatives

/-! Ordered injections are counted with the full factorial and one unambiguous orientation per slot. -/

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
def enumerated (N : ℕ+) (j : ℕ) :=
  (stratum N j).biUnion permutations

theorem enum_spec {a : List (Slot N)} :
    a ∈ enumerated N j ↔ a.Nodup ∧ a.length = j := by
  constructor
  · intro h
    obtain ⟨b,hb,e⟩ := mem_biUnion.mp h
    have u := List.mem_permutations.mp (List.mem_toFinset.mp e)
    exact ⟨u.nodup_iff.mpr (membership hb).1,u.length_eq.trans (membership hb).2.1.symm⟩
  · rintro ⟨hd,rfl⟩
    obtain ⟨b,hb,he⟩ := in_order a hd
    exact mem_biUnion.mpr ⟨b,hb,List.mem_toFinset.mpr (List.mem_permutations.mpr he.symm)⟩

theorem multiplicity {R : Type*} [AddCommMonoid R] (N : ℕ+) (j : ℕ)
    (f : List (Slot N) → R)
    (hsym : ∀ a b, a.Nodup → a.Perm b → f a = f b) :
    ∑ a ∈ enumerated N j, f a = j.factorial • ∑ a ∈ stratum N j, f a := by
  rw [enumerated,sum_biUnion (separate_perms N j),Finset.smul_sum]
  refine sum_congr rfl fun a ha => ?_
  have ht : (permutations a).card = j.factorial := by
    rw [permutations,List.toFinset_card_of_nodup
      (List.nodup_permutations a (membership ha).1), List.length_permutations,
      ← (membership ha).2.1]
  calc
    _ = ∑ _ ∈ permutations a, f a := sum_congr rfl fun b hb =>
      (hsym a b (membership ha).1
        (List.mem_permutations.mp (List.mem_toFinset.mp hb)).symm).symm
    _ = _ := by rw [sum_const,ht]

end
end TargetThinCollisions

#print axioms TargetThinCollisions.enumerated
#print axioms TargetThinCollisions.enum_spec
#print axioms TargetThinCollisions.multiplicity
