import WeightTurn.Defect
import NullTwist.Uniform

/-! Reduction modulo any stable space of errors, without decomposing membership in that space by weight. The whole lower sum is tested as one insertion. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap OrderedIndex

variable {tr : Trajectory} {R : Renormalization tr} {A : Submodule ℂ Fam}
  {G : Set Label}

def testLower (R : Renormalization tr) (A : Submodule ℂ Fam) : Prop :=
  ∀ d V, PureWeight d V → select d (fam R V) ∈ A

theorem turn_iff (s : NullTwist.Stable A) (F : Fam) :
    (2:ℂ) • familyQuarter F ∈ A ↔ F ∈ A := by
  refine ⟨fun h => ?_,fun h => Submodule.smul_mem _ _ (s _ h)⟩
  have u := A.smul_mem (2:ℂ)⁻¹ h
  rw [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at u
  have g := s _ (s _ (s _ u))
  rwa [NullTwist.turn_four] at g

theorem by_weight :
    NullTwist.equivariant R A ↔ ∀ d V, PureWeight d V → discrepancy R V ∈ A := by
  refine ⟨fun h _ V _ => h V,fun h V => ?_⟩
  obtain ⟨n,p⟩ := exists_dim V
  change discrepancy R V ∈ A
  rw [← parts p,map_sum]
  exact Submodule.sum_mem _ fun d _ => h d _ (homogeneous_part d V)

theorem extract (r : Covariant R) (s : NullTwist.Stable A) :
    NullTwist.equivariant R A ↔ testLower R A := by
  rw [by_weight]
  exact forall_congr' fun d => forall_congr' fun V => forall_congr' fun h =>
    by rw [disparity r h,turn_iff s]

theorem extracts (r : Covariant R) (s : NullTwist.Stable A)
    (g : Submodule.span ℂ G = ⊤) :
    NullTwist.onSeeds R G A ↔ testLower R A :=
  (NullTwist.span_iff g).trans (extract r s)

end WeightTurn

#print axioms WeightTurn.turn_iff
#print axioms WeightTurn.by_weight
#print axioms WeightTurn.extract
#print axioms WeightTurn.extracts
