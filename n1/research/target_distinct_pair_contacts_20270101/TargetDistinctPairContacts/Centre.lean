import TargetDistinctPairContacts.Repeat

/-! Identification with the two original chiral bilinears and the first centered coefficient. -/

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
theorem site_word (x : Paper.Lattice N) :
    massSite x = (2 : ℂ) • ∑ i : Fin 3 × Bool, mark (x,i) 1 := by
  rw [massSite,raw_site]
  simp only [mark_one,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  module

def loadAt (x : Paper.Lattice N) : ℝ :=
  ∑ i : Fin 3 × Bool, first β hc (x,i)

theorem load_nonneg (x : Paper.Lattice N) : 0 ≤ loadAt β hc x :=
  Finset.sum_nonneg fun _ _ => first_nonneg β hc _

theorem site_single (x : Paper.Lattice N) :
    (read N β c hc (massSite x)).re = 2 * loadAt β hc x := by
  rw [site_word,map_smul,smul_eq_mul,map_sum]
  simp [loadAt,first,Complex.mul_re,Complex.re_sum]

theorem load_marginal (x : Paper.Lattice N) :
    marginal β hc x = 12 + 2 * loadAt β hc x := by
  have u := site_single β hc x
  rw [massSite,map_sub,map_smul,smul_eq_mul,unit_read,mul_one] at u
  simp at u
  unfold marginal
  linarith

theorem load_sum (N : ℕ+) :
    ∑ x : Paper.Lattice N, loadAt β hc x = ‖oddMass N β c‖ := by
  have e := total_marginal N β hc
  simp only [load_marginal, Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,←Finset.mul_sum] at e
  linarith

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.site_word
#print axioms TargetDistinctPairContacts.loadAt
#print axioms TargetDistinctPairContacts.load_nonneg
#print axioms TargetDistinctPairContacts.site_single
#print axioms TargetDistinctPairContacts.load_marginal
#print axioms TargetDistinctPairContacts.load_sum
