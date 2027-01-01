import Step05ActualComparisonExteriorInputSourceWords432
import Step05ActualExternalBankEvenOutputSupport432

/-! Canonical raw/inherited exterior coefficients in the actual
original output basis, as exact distinct physical word branches.
Works on the actual complete centered input symbols, not invented
scalar approximations. The comparison role may instead use the
original complete region branch source just proved. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualWickOrderedRecords851
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {σ:Type}[Fintype σ][LinearOrder σ]

def actualCanonicalExteriorSourceWords432
    (x:ExteriorAlgebra ℂ (σ→₀ℂ)):List (ActualExteriorSourceWord432 σ):=
  (Finset.univ:Finset (Finset σ)).toList.map fun I=>
    (actualOutputCoefficient I x,I.sort)

theorem actualCanonicalExteriorSourceWordBasis432
    (x:ExteriorAlgebra ℂ (σ→₀ℂ))(I:Finset σ):
    actualExteriorSourceWordValue432 (actualOutputCoefficient I x,I.sort) =
      actualOutputCoefficient I x • actualOutputBasis (O:=σ) I:=by
  unfold actualExteriorSourceWordValue432 actualWickSideExteriorWord432 signedBasis
  rw [←actualOutputBasisSortedWord432]

theorem actualCanonicalExteriorSourceWords432_exact
    (x:ExteriorAlgebra ℂ (σ→₀ℂ)):
    ((actualCanonicalExteriorSourceWords432 x).map actualExteriorSourceWordValue432).sum=x:=by
  classical
  unfold actualCanonicalExteriorSourceWords432
  simp only [List.map_map,Function.comp_def,actualCanonicalExteriorSourceWordBasis432]
  rw [←List.sum_toFinset _ (Finset.nodup_toList (s:=(Finset.univ:Finset (Finset σ)))),Finset.toList_toFinset]
  exact (actualOutputBasis (O:=σ)).sum_repr x

theorem actualCanonicalExteriorSourceWords432_distinct
    (x:ExteriorAlgebra ℂ (σ→₀ℂ))(w:ActualExteriorSourceWord432 σ)
    (hw:w∈actualCanonicalExteriorSourceWords432 x):w.2.Nodup:=by
  rcases List.mem_map.mp hw with ⟨I,hI,rfl⟩
  exact Finset.sort_nodup _ _

def actualCanonicalExteriorRadius432(v:ℝ)(x:ExteriorAlgebra ℂ (σ→₀ℂ)):ℝ :=
  ∑I:Finset σ,‖actualOutputCoefficient I x‖*v^I.card

theorem actualCanonicalExteriorSourceWords432_price (v:ℝ)
    (x:ExteriorAlgebra ℂ (σ→₀ℂ)):
    ((actualCanonicalExteriorSourceWords432 x).map (actualExteriorSourceWordPrice432 v)).sum =
      actualCanonicalExteriorRadius432 v x:=by
  classical
  unfold actualCanonicalExteriorSourceWords432 actualCanonicalExteriorRadius432
  simp only [List.map_map,Function.comp_def,actualExteriorSourceWordPrice432,Finset.length_sort]
  rw [←List.sum_toFinset _ (Finset.nodup_toList (s:=(Finset.univ:Finset (Finset σ)))),Finset.toList_toFinset]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCanonicalExteriorSourceWords432_exact
#print axioms Step17Source.Occupied.Marked.actualCanonicalExteriorSourceWords432_distinct
#print axioms Step17Source.Occupied.Marked.actualCanonicalExteriorSourceWords432_price
