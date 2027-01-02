import SelectedSector.AxialFlux
import SelectedSector.ProbeLower

/-! Expand the current and its reflected partner on the very same finite roster. A single coefficient identity transports the divergence and every ordered two-current read, including a spectator word. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr} {i N : ℕ}

variable (U : Fin 4 → TimeCurrent D)

abbrev CurrentRow := (ν : Fin 4) → Fin 2 → Fin (U ν).count → ℂ

def currentRow : CurrentRow U := fun ν => (U ν).coeff

def readRow (X : CurrentRow U) (α : Fin 2)
    (F : (ν : Fin 4) → Fin (U ν).count → ℂ) : ℂ :=
  ∑ ν, ∑ j, X ν α j * F ν j

abbrev OrderedKernel :=
  Fin 2 → (ν μ : Fin 4) → Fin (U ν).count → Fin (U μ).count → ℂ

def rowPair (X Y : CurrentRow U) (F : OrderedKernel U) : ℂ :=
  ∑ α, ∑ ν, ∑ μ, ∑ j, ∑ k, star (X ν α j) * Y μ α k * F α ν μ j k

variable {U} {X Y : CurrentRow U} {s t : ℂ}

theorem readRow_expand (h : currentRow U = s • X + t • Y) (α : Fin 2)
    (F : (ν : Fin 4) → Fin (U ν).count → ℂ) :
    readRow U (currentRow U) α F = s*readRow U X α F + t*readRow U Y α F := by
  simp only [h,readRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem rowPair_expand (h : currentRow U = s • X + t • Y) (F : OrderedKernel U) :
    (rowPair U (currentRow U) (currentRow U) F).re = mixedRead s t
      (rowPair U X X F) (rowPair U X Y F) (rowPair U Y X F) (rowPair U Y Y F) := by
  unfold mixedRead rowPair
  rw [h]
  apply congrArg Complex.re
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,star_add,star_mul']
  ring

#print axioms XuGap.SelectedSector.CurrentRow
#print axioms XuGap.SelectedSector.currentRow
#print axioms XuGap.SelectedSector.readRow
#print axioms XuGap.SelectedSector.OrderedKernel
#print axioms XuGap.SelectedSector.rowPair
#print axioms XuGap.SelectedSector.readRow_expand
#print axioms XuGap.SelectedSector.rowPair_expand
end XuGap.SelectedSector
