import NativeFlow.Variables
import NativeFlow.Slots
import NativeFlow.Convert

/-! Restore physical units separately inside each derivative slot. All contributions with the same derivative list are summed before reading the polynomial. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

variable {d : ℕ} {J : Label →ₗ[ℂ] Raw}
variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {R W : List (Layer Field d)} {A : Start d}
variable {F : Terminal}

def out (tr : Trajectory) (w : Width) (N : ℕ) (F : Terminal) (d : ℕ) :
    Rows Field Unit d →ₗ[ℂ] Native :=
  writeAt ((scaled (tr.a N)).toLinearMap.comp (pack F d)) (radius tr w N) d

theorem expression (tr : Trajectory) (w : Width) (N : ℕ) (F : Terminal)
    (x : Rows Field Unit d) (γ : List (Fin 4)) :
    out tr w N F d x γ =
      radius tr w N ^ γ.length • scaled (tr.a N) (emit (pack F d) d x γ) := by
  rw [out,direction,emit_at,emit_at,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  · exact (map_zero _).symm

theorem out_dim (e : degreeTest F d) (x : Rows Field Unit d) (γ : List (Fin 4)) :
    out tr w N F d x γ ∈ LatticeGap.polyDim (d - 2 * γ.length) := by
  rw [expression]
  apply Submodule.smul_mem
  apply lattice_mem (tr.a_pos N)
  rw [collect_at]
  apply Submodule.sum_mem
  intro j _
  split
  next b =>
    have c := cost j
    exact polyDim_mono (by rw [b]; omega : field j ≤ d - 2*γ.length)
      (e _ (pos j) (small j) _)
  · exact zero_mem _

theorem out_spin (e : spinTest F d) (x : Rows Field Unit d) (γ : List (Fin 4)) :
    out tr w N F d (action quarter Unit d x) γ = rawQuarter (out tr w N F d x γ) := by
  rw [expression,expression,map_smul,charge,collect_at,collect_at,map_sum rawQuarter]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split
  · exact e _ (pos j) (small j) _
  · exact (map_zero _).symm

end NativeFlow

#print axioms NativeFlow.expression
#print axioms NativeFlow.out_dim
#print axioms NativeFlow.out_spin
