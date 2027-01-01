import ChargeLimit.IRAllowed
import ChargeLimit.IRMatch

/-! Uniform replacement of each centered transfer by the angular term. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Annulus (axis index)
open Screening (mesh mesh_pos)
open Propagator (momentum)
variable {N : ℕ+} {k : Lattice N}

theorem term_bound (e : i ≠ j) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ+}, 4 ≤ N.val → ∀ k : Lattice N,
      |mesh N ^ 2 * Screening.value i j (momentum k) (mesh N) -
        Annulus.lead i j (index k)| ≤
      C * (mesh N * (1/‖index k‖^3) + 1/‖index k‖^5) := by
  obtain ⟨C,hC,h⟩ := uniform i j
  obtain ⟨B,hB,b⟩ := uniform i i
  refine ⟨C+B,by positivity,?_⟩
  intro N n k
  have hp := h (ratio_pos k).le (allowed n k j)
  have hm := b (ratio_pos k).le (allowed n k i)
  let L (l : Fin 4) := Screening.even (curve i l (rad k) (omega k)) (ratio k) -
    coefficient i l (omega k) * ratio k^2
  have he : mesh N ^ 2 * Screening.value i j (momentum k) (mesh N) -
      Annulus.lead i j (index k) = ratio k ^ 2 * (L j - L i) := by
    simp only [L,centered,Screening.value]
    rw [factor,← angular e (omega_unit k),← multiply k]
    ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _),← cost_eq]
  have hh := (abs_sub (L j) (L i)).trans (add_le_add hp hm)
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq
  ring

end ChargeLimit.Infrared
