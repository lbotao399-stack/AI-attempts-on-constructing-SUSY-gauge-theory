import TargetThinColours.Packing

/-! A callable contact polynomial in the shifted physical field for every local multiplicity. -/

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
def normal (X : Grassmann N) : ℕ → Grassmann N
  | 0 => 1
  | 1 => X
  | 2 => X^2 + (2 : ℂ) • X + (3 : ℂ) • (1 : Grassmann N)
  | 3 => X^3 + (6 : ℂ) • X^2 + (15 : ℂ) • X + (12 : ℂ) • (1 : Grassmann N)
  | _ + 4 => 0

theorem resolved (x : Root N) (k : ℕ) :
    packed (List.replicate k x) = normal (field x) k := by
  rw [copies]
  match k with
  | 0 => exact diagonal x
  | 1 => exact one x
  | 2 => exact quadratic x
  | 3 => exact cubic x
  | n+4 => exact no_four x (by omega)

theorem filter_root (x : Root N) (l : List (Root N)) :
    l.filter (· == x) = List.replicate (l.count x) x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases e : y = x
    · subst y
      simp [ih,List.replicate_succ]
    · simp [e,ih]

theorem root_count {x y : Root N} (e : y ≠ x) (l : List (Root N)) :
    (l.filter (fun z => !(z == x))).count y = l.count y := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    by_cases g : z = x
    · subst z
      simp [ih,Ne.symm e]
    · simp [g,ih,List.count_cons]

theorem peel (x : Root N) (l : List (Root N)) :
    packed l = normal (field x) (l.count x) *
      packed (l.filter (fun z => !(z == x))) := by
  have pe := List.filter_append_perm (· == x) l
  rw [filter_root] at pe
  have d : (List.replicate (l.count x) x).Disjoint (l.filter (fun z => !(z == x))) := by
    intro y hy hz
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hy
    simp at hz
  rw [← packed_perm pe,packed_append d,resolved]

end
end TargetThinColours

#print axioms TargetThinColours.normal
#print axioms TargetThinColours.resolved
#print axioms TargetThinColours.filter_root
#print axioms TargetThinColours.root_count
#print axioms TargetThinColours.peel
