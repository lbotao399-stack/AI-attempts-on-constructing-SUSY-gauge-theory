import NativeDelay.Degree

/-! A genuine smooth and free nonzero test in every eighth weight. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open WeightTurn
open LatticeGap (word wordWeight polyDim Factor rawDim classicalZero labelsUpTo_le Smooth turn)
open LatticeDag.Symmetry (word_append)
open Recon.Quarter
variable {d i N : ℕ} {tr : Trajectory} {D : Renormalization tr} {v : Label}

open LatticeGap LatticeDag LatticeDag.Symmetry

def powerLabel (j : ℕ) : Label :=
  ⟨classicalZero.mkQ (face ^ (j+1)), labelsUpTo_le _ (Submodule.mem_map_of_mem (face_dim j))⟩

theorem power_pure (j : ℕ) : PureWeight (8*(j+1)) (powerLabel j) := by
  apply Subtype.ext
  rw [at_rep _ (V := powerLabel j) (P := face ^ (j+1)) rfl]
  rw [layer.grade (face_layer j)]
  rfl

theorem power_free (j : ℕ) : powerLabel j ∉ freeNull := by
  intro e
  have q := free_poly.mp
    ((free_mk (V := powerLabel j) (P := face ^ (j+1)) rfl).mp e) line freeLine
  rw [map_pow,face_value,← map_pow] at q
  exact (pow_ne_zero (j+1) (by norm_num : (4:ℂ) ≠ 0))
    ((algebraMap ℂ (Smooth.Grassmann line.size)).injective (q.trans (map_zero _).symm))

theorem power_nz (j : ℕ) : powerLabel j ≠ 0 :=
  fun e => power_free j (e.symm ▸ (zero_mem freeNull))

theorem missed (j : ℕ) : window j (powerLabel j) = 0 := by
  have h : part (8*(j+1)) (powerLabel j) = powerLabel j := power_pure j
  rw [← h,window_part,if_neg (by omega)]

end NativeDelay

#print axioms NativeDelay.power_pure
#print axioms NativeDelay.power_free
#print axioms NativeDelay.power_nz
#print axioms NativeDelay.missed
