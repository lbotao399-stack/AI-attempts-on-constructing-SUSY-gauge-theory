import TargetDistinctPairContacts.Centre

/-! Only equal charge pairs are removed. Distinct labels at the very same site are retained. -/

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
def intensity (x y : Paper.Lattice N) : ℝ :=
  1/2 * ∑ i : Fin 3 × Bool, ∑ j : Fin 3 × Bool, edge β hc (x,i) (y,j)

theorem intensity_nonneg (x y : Paper.Lattice N) : 0 ≤ intensity β hc x y :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => edge_nonneg β hc _ _)

theorem diagonal_cost (x y : Paper.Lattice N) :
    (∑ i : Fin 3 × Bool, ∑ j : Fin 3 × Bool,
      if (x,i) = (y,j) then 1 + 2 * first β hc (x,i) else 0) =
    if x = y then 6 + 2 * loadAt β hc x else 0 := by
  by_cases e : x = y
  · subst y
    simp [loadAt,Finset.sum_add_distrib,Finset.mul_sum]
  · simp [e]

theorem site_pair (x y : Paper.Lattice N) :
    1/8 * (read N β c hc (massSite x * massSite y)).re =
      intensity β hc x y - if x = y then 3 + loadAt β hc x else 0 := by
  rw [site_word,site_word,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,Finset.sum_mul,map_sum]
  simp only [Finset.mul_sum,map_sum,Complex.re_sum,← Complex.ofReal_ofNat (n := 2),
    Complex.re_ofReal_mul,pair_debit]
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib]
  rw [diagonal_cost,intensity]
  split <;> ring

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.intensity
#print axioms TargetDistinctPairContacts.intensity_nonneg
#print axioms TargetDistinctPairContacts.diagonal_cost
#print axioms TargetDistinctPairContacts.site_pair
