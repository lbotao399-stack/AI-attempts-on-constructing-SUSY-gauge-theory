import TargetBilinearContacts.Contact

/-! Work before integration with the literal sum of the two chiral bilinears, retaining the minus twelve identity at each site. -/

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
def massSite (x : Paper.Lattice N) : Grassmann N :=
  localRawMass x - (12 : ℂ) • 1

theorem unfit (x : Paper.Lattice N) (r : Bool → ℂ)
    (hr : ∀ k, ∑ u, r u * Z (.bilinear u) (.bilinear k) = 1) :
    (∑ u, r u • site Z u x) = massSite x := by
  simp only [site,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,hr,one_smul]
  rw [Fintype.sum_bool]
  exact literalBilinears x (trivialField (N*2))

theorem site_read (x y : Paper.Lattice N) (β : ℝ) (hc : IsCutoff c) (r : Bool → ℂ)
    (hr : ∀ k, ∑ u, r u * Z (.bilinear u) (.bilinear k) = 1) :
    (∑ u, ∑ v, r u * r v * read N β c hc (site Z u x * site Z v y)) =
      read N β c hc (massSite x * massSite y) := by
  rw [← unfit x r hr, ← unfit y r hr]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sites {β : ℝ} (a : ℝ) (hc : IsCutoff c) (hz : Blocks Z)
    (g : Space → Space → ℂ) (u v : Bool) :
    probe N a β c Z g u v =
    ∑ x : Paper.Lattice N, ∑ y : Paper.Lattice N, (a:ℂ)^8 * g (position a x) (position a y) *
      read N β c hc (site Z u x * site Z v y) := by
  rw [← Fintype.sum_prod_type' (f := fun x y => (a:ℂ)^8 * g (position a x) (position a y) *
    read N β c hc (site Z u x * site Z v y))]
  unfold probe latticeCorrelation
  refine Fintype.sum_equiv (finTwoArrowEquiv _) _ _ ?_
  intro x
  simp only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,labels]
  change (a:ℂ)^8 * g (position a (x 0)) (position a (x 1)) * expectation β c
    (fun U => (∑ k, Z (.bilinear u) k • latticeField (x 0) U k) *
      (∑ k, Z (.bilinear v) k • latticeField (x 1) U k)) = _
  simp_rw [row hz]
  rfl

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.massSite
#print axioms TargetBilinearContacts.unfit
#print axioms TargetBilinearContacts.site_read
#print axioms TargetBilinearContacts.sites
