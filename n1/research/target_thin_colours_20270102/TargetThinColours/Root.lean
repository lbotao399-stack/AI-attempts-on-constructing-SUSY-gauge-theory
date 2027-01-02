import TargetThinCollisions.Application

/-! Restoring the site, chirality and ordered spin basis before taking any color sum. -/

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
abbrev Root (N : ℕ+) := Paper.Lattice N × Bool

def place (r : Root N) (u : Fin 3) : Slot N := (r.1,u,r.2)

def placeAll (r : Fin j → Root N) (u : Fin j → Fin 3) : Fin j → Slot N :=
  fun i => place (r i) (u i)

def split (N : ℕ+) (j : ℕ) :
    (Fin j → Slot N) ≃ (Fin j → Root N) × (Fin j → Fin 3) where
  toFun v := (fun i => ((v i).1,(v i).2.2),fun i => (v i).2.1)
  invFun p := placeAll p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

def choices (r : Fin j → Root N) : Finset (Fin j → Fin 3) :=
  univ.filter (fun u => Function.Injective (placeAll r u))

theorem mem_choices (r : Fin j → Root N) (u : Fin j → Fin 3) :
    u ∈ choices r ↔ Function.Injective (placeAll r u) := by
  simp [choices]

theorem decompose {R : Type*} [AddCommMonoid R] (f : (Fin j → Slot N) → R) :
    ∑ v ∈ TargetThinCollisions.injective N j, f v =
      ∑ r : Fin j → Root N, ∑ u ∈ choices r, f (placeAll r u) := by
  classical
  simp only [TargetThinCollisions.injective,choices,sum_filter]
  rw [← Equiv.sum_comp (split N j).symm,Fintype.sum_prod_type]
  rfl

end
end TargetThinColours

#print axioms TargetThinColours.Root
#print axioms TargetThinColours.place
#print axioms TargetThinColours.placeAll
#print axioms TargetThinColours.split
#print axioms TargetThinColours.choices
#print axioms TargetThinColours.mem_choices
#print axioms TargetThinColours.decompose
