import TargetThinColours.Uniform

/-! A finite separation of the first color choice works at every multiplicity, including overfull roots. -/

namespace TargetThinColours
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding word factors
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinCollisions TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem sum_colours {R : Type*} [AddCommMonoid R] {k : ℕ} (f : (Fin (k+1) → Fin 3) → R) :
    ∑ u, f u = ∑ a : Fin 3, ∑ b : Fin k → Fin 3, f (Fin.cons a b) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin 3)) f,Fintype.sum_prod_type]
  rfl

theorem one (r : Root N) : singlet (fun _ : Fin 1 => r) = field r := by
  rw [constant_singlet, sum_colours]
  unfold field
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_unique,if_pos (Function.injective_of_subsingleton _)]
  simp [word,List.ofFn_succ]

theorem two (r : Root N) :
    singlet (fun _ : Fin 2 => r) =
      ∑ a : Fin 3, ∑ b : Fin 3, if a = b then 0 else
       TargetDistinctPairContacts.mark (place r a) 1 *
       TargetDistinctPairContacts.mark (place r b) 1 := by
  rw [constant_singlet, sum_colours]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_colours]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_unique]
  by_cases e : a = b
  · subst b
    simp [Fin.cons_injective_iff]
  · simp [Fin.cons_injective_iff,word,List.ofFn_succ,e]
    exact fun hn => (hn (Function.injective_of_subsingleton _)).elim

end
end TargetThinColours

#print axioms TargetThinColours.sum_colours
#print axioms TargetThinColours.one
#print axioms TargetThinColours.two
