import NativeBound.Coordinates
import NativeFlow.Power

/-! Compute terminal costs before inserting the column. The only scalar tests are coefficients of the raw stencil on fixed field basis elements. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

open LatticeGap (Factor wordWeight)
open LatticeDag.Symmetry (coeffL)
variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}

abbrev Slot (d : ℕ) := Fin (Module.finrank ℂ (LevelFlow.Field d))

def basis (d : ℕ) := Module.finBasis ℂ (LevelFlow.Field d)

def expense (F : Terminal) (l : List Factor) (n : ℕ) :=
  ∑ k : Slot n, ‖coeffL l (F n (basis n k))‖

def costAt (F : Terminal) (l : List Factor) (d : ℕ) :=
  ∑ j : Index Unit d, expense F l (field j)

theorem unit_nonneg (F : Terminal) (l : List Factor) (n : ℕ) :
    0 ≤ expense F l n := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem basis_bound (F : Terminal) (l : List Factor) (n : ℕ) (x : LevelFlow.Field n) :
    ‖coeffL l (F n x)‖ ≤ expense F l n * ‖x‖ := by
  conv_lhs => rw [← (basis n).sum_equivFun x]
  rw [map_sum,map_sum,expense,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,map_smul,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (show ‖coordMap n x i‖ ≤ ‖x‖ from
    (norm_le_pi_norm (coordMap n x) i).trans (coord_norm n x).ge) (norm_nonneg _)

theorem word_bound (F : Terminal) (l : List Factor) (x : Rows LevelFlow.Field Unit d)
    (γ : List (Fin 4)) :
    ‖coeffL l (emit (pack F d) d x γ)‖ ≤ costAt F l d * ‖x‖ := by
  rw [collect_at,map_sum,costAt,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split
  · exact (basis_bound _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (unit_nonneg _ _ _))
  · rw [map_zero,norm_zero]
    exact mul_nonneg (unit_nonneg _ _ _) (norm_nonneg _)

end NativeBound

#print axioms NativeBound.unit_nonneg
#print axioms NativeBound.basis_bound
#print axioms NativeBound.word_bound
