import ChargeLimit.TurnLength
import ChargeLimit.TurnHopping

/-! The same perturbation price for each orientation, including wrapped shifts at small periods. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ComplexLink

open Matrix
open Tree (Vec Mat)
variable {i j a b : Fin 3} {z : ℂ} {v : Vec}

open Relative (Bound)
open Propagator (green)
variable {N : ℕ+} {cut : Lattice N} {k : Fin 4} {A : Tree.Links N}
variable {u : Lattice N → ℝ} {L : Lattice N → Color} {s : ℝ}

open Chart.Coordinates (vector vector_bound total_nonneg total_norm)
variable {x : Lattice N} {P : Patch}

lemma block_small (cut : Lattice N) (k : Fin 4) (h : length A * ‖z‖ < P.radius) :
    Small (block cut k A z) (cost P A z k) := by
  have ht (x : Lattice N) : ‖vector A (x,k)‖ * ‖z‖ < P.radius := by
    exact (mul_le_mul_of_nonneg_right
      ((vector_bound _ _).trans (length_norm _)) (norm_nonneg _)).trans_lt h
  constructor
  · intro x i j
    rw [block,Matrix.smul_apply,norm_smul,mark_norm,one_mul]
    exact P.scale (ht x) _ _
  intro x i
  rw [block,Matrix.smul_apply,norm_smul,mark_norm,one_mul]
  exact P.diagonal (ht x) _

theorem orientations (cut : Lattice N) (k : Fin 4) (h : length A * ‖z‖ < P.radius)
    (hl : P.K * (length A * ‖z‖) ≤ 1) :
    Bound cut (forward cut k A z) (600 * (P.K * (length A * ‖z‖))) ∧
    Bound cut (backward cut k A z) (600 * (P.K * (length A * ‖z‖))) := by
  have hs := block_small cut k h
  have hu := layer_bound P A z k
  have hp := mul_nonneg P.pos.le (mul_nonneg (length_nonneg A) (norm_nonneg z))
  refine ⟨hs.price _ _ hu hp hl,?_⟩
  rw [backward_eq]
  refine (hs.back (shift N k)).price _ _ ?_ hp hl
  exact (Equiv.sum_comp (shift N k).symm (fun x => cost P A z k x ^ 2)).le.trans hu

end ChargeLimit.ComplexLink
