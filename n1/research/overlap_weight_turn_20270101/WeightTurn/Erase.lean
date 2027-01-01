import WeightTurn.Extract
import WeightTurn.Assemble
import OrderedIndex.Double

/-! On homogeneous labels the existing Reynolds comparison removes exactly the indicated lower part. The required reflection hypothesis concerns the very map being compared. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap OrderedIndex

variable {tr : Trajectory} {R : Renormalization tr} {V : Label} {d : ℕ}

theorem turn_injective : Injective familyQuarter := by
  intro F G e
  rw [← NullTwist.turn_four F,← NullTwist.turn_four G,e]

theorem mean_full (r : Covariant R) : projectMap R = halfTurnMean R := by
  have q : conjugate (conjugate R) = R := by
    apply ren_ext
    intro i N V γ
    have k : fam R (lpar V) i N γ = par (R.ren i N V γ) :=
      congrArg (fun F : Fam => F i N γ) (r.par V)
    change R.ren i N (lpar V) γ = _ at k
    rw [conjugate_ren,conjugate_ren,lQuarter_four,LatticeCharacter.square,
      raw_square,k,par_par]
  unfold projectMap
  rw [q,OrderedIndex.midpoint_self,OrderedIndex.midpoint_self]
  rfl

theorem rejected_part (r : Covariant R) (h : PureWeight d V) :
    fam R V - fam (projectMap R) V = select d (fam R V) := by
  apply turn_injective
  rw [map_sub,mean_full r,←mean_quarter r,family_mean,lQuarter_four]
  have e : familyQuarter (fam R V) - fam R (lQuarter V) =
      (2:ℂ) • familyQuarter (select d (fam R V)) := disparity r h
  calc
    _ = (2:ℂ)⁻¹ • (familyQuarter (fam R V) - fam R (lQuarter V)) := by module
    _ = _ := by rw [e,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem rejected_sum (r : Covariant R) (h : V ∈ Label.dim d) :
    fam R V - fam (projectMap R) V =
      ∑ j ∈ Finset.range (d+1), select j (fam R (part j V)) := by
  conv_lhs => rw [← parts h,map_sum,map_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => rejected_part r (homogeneous_part j V)

theorem lower_price (r : Covariant R) (h : V ∈ Label.dim d)
    (i N : ℕ) (γ : List (Fin 4)) :
    R.ren i N V γ - (projectMap R).ren i N V γ ∈ polyDim (d - (2*γ.length + 2)) := by
  change (fam R V - fam (projectMap R) V) i N γ ∈ _
  rw [rejected_sum r h]
  simp only [Finset.sum_apply,Finsupp.finset_sum_apply,select_apply]
  refine Submodule.sum_mem _ fun j hj => ?_
  have b := Finset.mem_range.mp hj
  exact OneMap.polyDim_mono (show j - (2*γ.length + 2) ≤ _ by omega)
    (lower_dim (R.ren_dim i N j (part j V) (fixed j V) γ) j _)

end WeightTurn

#print axioms WeightTurn.turn_injective
#print axioms WeightTurn.mean_full
#print axioms WeightTurn.rejected_part
#print axioms WeightTurn.rejected_sum
#print axioms WeightTurn.lower_price
