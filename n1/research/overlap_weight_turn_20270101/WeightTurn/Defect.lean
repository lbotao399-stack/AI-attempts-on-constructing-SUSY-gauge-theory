import WeightTurn.Filter
import WeightTurn.Mismatch

/-! At one cutoff the entire commutator with the quarter turn is twice the quarter turn of the extracted lower part. This identity is on the original coefficients. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap OrderedIndex

variable {tr : Trajectory} {R : Renormalization tr} {i N d : ℕ} {V : Label}

theorem difference (r : Reflects R i N) (h : PureWeight d V) (γ : List (Fin 4)) :
    rawQuarter (R.ren i N V γ) - R.ren i N (lQuarter V) γ =
      (2:ℂ) • rawQuarter (lower d γ.length (R.ren i N V γ)) := by
  apply ext_coeff
  intro l
  rw [map_sub,map_smul,smul_eq_mul,wrong_coeff r h,coeff_quarter,coeff_quarter,lower_coeff]
  split <;> ring

def discrepancy (R : Renormalization tr) : Label →ₗ[ℂ] Fam :=
  familyQuarter.comp (fam R) - (fam R).comp lQuarter

theorem discrepancy_at (r : Reflects R i N) (h : PureWeight d V) :
    discrepancy R V i N = ((2:ℂ) • familyQuarter (select d (fam R V))) i N := by
  ext1 γ
  exact difference r h γ

theorem disparity (r : Covariant R) (h : PureWeight d V) :
    discrepancy R V = (2:ℂ) • familyQuarter (select d (fam R V)) :=
  funext fun i => funext fun N => discrepancy_at (of_covariant r i N) h

theorem discrepancy_low (r : Reflects R i N) (h : V ∈ Label.dim 7) :
    discrepancy R V i N = 0 := by
  have z : ∀ d ∈ Finset.range (7+1), discrepancy R (part d V) i N = 0 := by
    intro d hd
    ext1 γ
    change rawQuarter (R.ren i N (part d V) γ) - R.ren i N (lQuarter (part d V)) γ = 0
    exact sub_eq_zero.mpr (exact_small r (homogeneous_part d V) γ
      (by have := Finset.mem_range.mp hd;omega)).symm
  rw [← parts h,map_sum]
  simp only [Finset.sum_apply]
  exact Finset.sum_eq_zero z

end WeightTurn

#print axioms WeightTurn.difference
#print axioms WeightTurn.discrepancy_at
#print axioms WeightTurn.disparity
#print axioms WeightTurn.discrepancy_low
