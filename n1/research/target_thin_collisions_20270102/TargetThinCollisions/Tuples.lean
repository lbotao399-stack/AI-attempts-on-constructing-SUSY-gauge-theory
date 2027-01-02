import TargetThinCollisions.Factorial

/-! Transport the exact multiplicity from the ordered subsets to arbitrary injective assignments. -/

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
def injective (N : ℕ+) (j : ℕ) : Finset (Fin j → Slot N) :=
  univ.filter Function.Injective

theorem enumeration {R : Type*} [AddCommMonoid R] (N : ℕ+) (j : ℕ)
    (f : List (Slot N) → R) :
    ∑ v ∈ injective N j, f (List.ofFn v) = ∑ l ∈ enumerated N j, f l := by
  refine Finset.sum_bij (fun v _ => List.ofFn v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    exact enum_spec.mpr ⟨List.nodup_ofFn.mpr (mem_filter.mp hv).2,List.length_ofFn⟩
  · exact fun _ _ _ _ e => List.ofFn_injective e
  · intro l hl
    obtain ⟨hd,he⟩ := enum_spec.mp hl
    let v := fun i : Fin j => l.get (Fin.cast he.symm i)
    have h : List.ofFn v = l := (List.ofFn_congr he l.get).symm.trans (List.ofFn_get l)
    refine ⟨v,mem_filter.mpr ⟨mem_univ _,List.nodup_ofFn.mp ?_⟩,h⟩
    rwa [h]

theorem sum_assignments {R : Type*} [AddCommMonoid R] (N : ℕ+) (j : ℕ)
    (f : List (Slot N) → R)
    (hsym : ∀ a b, a.Nodup → a.Perm b → f a = f b) :
    ∑ v ∈ injective N j, f (List.ofFn v) = j.factorial • ∑ a ∈ stratum N j, f a :=
  (enumeration N j f).trans (multiplicity N j f hsym)

end
end TargetThinCollisions

#print axioms TargetThinCollisions.injective
#print axioms TargetThinCollisions.enumeration
#print axioms TargetThinCollisions.sum_assignments
