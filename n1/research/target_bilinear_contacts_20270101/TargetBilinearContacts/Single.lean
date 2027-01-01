import TargetBilinearContacts.Correction

/-! Two original one-slot constant tests at fixed spacing determine the term omitted by an even-polynomial shortcut. -/

namespace TargetBilinearContacts
open YM.CF Paper Filter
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
open TargetOverlapRow
open TargetForceContacts

open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
variable {Z : Matrix Paper.Field Paper.Field ℂ}
def singleMode (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Paper.Field Paper.Field ℂ)
    (u : Bool) : ℂ :=
  latticeCorrelation (N := N) a β c Z (fun _ : Fin 1 => .bilinear u) (fun _ => 1)

theorem first_reading (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (h : Blocks Z) (u : Bool) :
    singleMode N a β c Z u = (a:ℂ)^4 * read N β c hc (column N Z u) := by
  let f := fun x : Paper.Lattice N => (a:ℂ)^4 * read N β c hc (site Z u x)
  calc
    _ = ∑ x, f x := by
      unfold singleMode latticeCorrelation
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ f ?_
      intro x
      simp only [mul_one, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
      change (a:ℂ)^4 * expectation β c (fun U =>
        ∑ k, Z (.bilinear u) k • latticeField (x 0) U k) = _
      simp_rw [row h]
      rfl
    _ = _ := by simp only [f, column, map_sum, Finset.mul_sum]

theorem single_match (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (h : Blocks Z)
    (r : Bool → ℂ) (hr : ∀ v, ∑ u, r u * Z (.bilinear u) (.bilinear v) = 1) :
    (a:ℂ)^4 * oddMass N β c = (1/2 : ℂ) * ∑ u, r u * singleMode N a β c Z u := by
  rw [centered_first N β hc, ← recover N r hr]
  simp only [map_sum, map_smul, smul_eq_mul, first_reading N a β hc h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.singleMode
#print axioms TargetBilinearContacts.first_reading
#print axioms TargetBilinearContacts.single_match
