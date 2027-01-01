import ChargeLimit.AliasDispersion
import ChargeLimit.AliasMinimal
import ChargeLimit.CouplingMeasured

/-! The exact Schur denominator in both phases, colors and physical link normalization. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}
variable {A B : Edges N} {V : Edges (N*2)}
open Screening (shape tone rootOf mesh wilsonCost)
variable {cut : Lattice N}

lemma profile (i : Fin 4) (f : Scalar N) (a : Fin 3) :
    Screening.probe i f a = edge i (if a = 2 then f else 0) := by
  funext j x
  by_cases h : a = 2 <;> by_cases e : j = i <;> simp [Screening.probe,h,edge,e]

lemma mono (e : i ≠ j) (h : Wave j t f) :
    Tree.effective (Screening.probe i f) = ratio t * Tree.kinetic (Screening.probe i f) := by
  rw [Tree.effective,Tree.kinetic,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [profile]
  apply cost e
  split
  · exact h
  exact ⟨h.pos,fun _ _ _ => rfl,by simp⟩

theorem physical (n : 1 < N.val) (e : i ≠ j) :
    HardStep.schurCost i j N = ratio (frequency N) * wilsonCost N := by
  rw [HardStep.schurCost,HardStep.mode,HardStep.mode,
    mono e (wave n _ _ false),mono e (wave n _ _ true),← Screening.cost (opposite N) e]
  simp only [shape,Bool.false_eq_true,if_false,if_true]
  ring

theorem strict (n : 1 < N.val) (e : i ≠ j) :
    0 < HardStep.schurCost i j N ∧ HardStep.schurCost i j N < wilsonCost N := by
  have hv : 0 < frequency N := Screening.lattice_pos n
  rw [physical n e]
  exact ⟨mul_pos (ratio_pos hv) (Screening.cost_pos n),
    mul_lt_of_lt_one_left (Screening.cost_pos n) (ratio_lt hv)⟩

end ChargeLimit.AxialSchur
