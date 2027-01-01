import WeightTurn.Phase
import WeightTurn.Invariant
import OrderedIndex.Family

/-! A finite extraction of the lower components of any row. The projection is defined independently of covariance. It does not mix sites or ordered derivative directions. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

open LatticeDag.OneMap OrderedIndex

def lower (d k : ℕ) : Module.End ℂ Raw :=
  ∑ m ∈ (Finset.range (d+1)).filter (fun m => exceptional d m k), piece m

theorem lower_apply (d k : ℕ) (P : Raw) :
    lower d k P =
      ∑ m ∈ (Finset.range (d+1)).filter (fun m => exceptional d m k), piece m P := by
  simp [lower,LinearMap.sum_apply]

theorem lower_coeff (d k : ℕ) (l : List Factor) (P : Raw) :
    coeffL l (lower d k P) =
      if exceptional d (wordWeight l) k then coeffL l P else 0 := by
  simp only [lower_apply,map_sum,pick,Finset.sum_ite_eq,Finset.mem_filter,Finset.mem_range]
  exact if_congr ⟨And.right,fun h => ⟨by have := h.2.1;omega,h⟩⟩ rfl rfl

theorem lower_dim {P : Raw} {n : ℕ} (p : P ∈ polyDim n) (d k : ℕ) :
    lower d k P ∈ polyDim (d - (2*k + 2)) := by
  rw [lower_apply]
  apply Submodule.sum_mem
  intro m h
  have a := (Finset.mem_filter.mp h).2.2.1
  exact OneMap.polyDim_mono (by omega) (gauge_dim p m)

def select (d : ℕ) : Fam →ₗ[ℂ] Fam where
  toFun F i N := Finsupp.onFinset (F i N).support
    (fun γ => lower d γ.length (F i N γ)) fun γ h => by
      rw [Finsupp.mem_support_iff]
      exact fun t => h (by simp only [t,map_zero])
  map_add' F G := by funext i N;ext1 γ;simp
  map_smul' c F := by funext i N;ext1 γ;simp

theorem select_apply (d : ℕ) (F : Fam) (i N : ℕ) (γ : List (Fin 4)) :
    select d F i N γ = lower d γ.length (F i N γ) := rfl

end WeightTurn

#print axioms WeightTurn.lower_apply
#print axioms WeightTurn.lower_coeff
#print axioms WeightTurn.lower_dim
#print axioms WeightTurn.select_apply
