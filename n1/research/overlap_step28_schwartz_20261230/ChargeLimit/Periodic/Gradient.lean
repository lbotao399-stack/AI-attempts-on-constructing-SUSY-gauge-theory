import ChargeLimit.Periodic.Reversal

/-! A single derivative weight suffices for the full charged gradient and its reversed partner. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate
namespace Probe
variable (p : Probe)

def slopeCap (m : ℝ) := max 4 (2 * gradientCap * scalePrice m)
def gradCap (m : ℝ) := slopeCap m + 1

lemma grad_large (m : ℝ) : 4 ≤ slopeCap m := le_max_left _ _
lemma grad_pos (m : ℝ) : 1 ≤ slopeCap m := (by norm_num : (1:ℝ) ≤ 4).trans (grad_large _)

lemma input_small (ht : p.length * ‖t‖ < 1) : ‖t‖ < 1 :=
  (le_mul_of_one_le_left (norm_nonneg _) p.ge_one).trans_lt ht

lemma change_gradient (hm : 0 < m) (ht : p.length * ‖t‖ < 1) :
    ‖p.R t - p.R 0‖ * (scalePrice m * p.length) ≤ slopeCap m * (p.length * ‖t‖) := by
  have hp := scale_pos hm
  have hn := p.pos
  refine (mul_le_mul_of_nonneg_right (p.R_disk.change (p.input_small ht))
    (by positivity : 0 ≤ scalePrice m * p.length)).trans ?_
  rw [show 2 * gradientCap * ‖t‖ * (scalePrice m * p.length) =
    2 * gradientCap * scalePrice m * (p.length * ‖t‖) by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right 4 _) (by positivity)

lemma grad_right (hm : 0 < m) :
    Bound p.length (gradCap m) (fun t => p.R t * p.Aₛ (p.mass m)) := by
  refine Bound.make p.pos.le (grad_pos m) ?_ ?_
  · exact (p.grad_norm (p.mass_pos hm)).1.trans (grad_large _)
  intro t ht
  rw [← Matrix.sub_mul]
  exact (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left (bound_A p.N Sc hm)
    (norm_nonneg _)).trans (p.change_gradient hm ht))

lemma grad_left (hm : 0 < m) :
    Bound p.length (gradCap m) (fun t => p.Aᵥ (p.mass m) * p.R t) := by
  refine Bound.make p.pos.le (grad_pos m) ?_ ?_
  · exact (p.grad_norm (p.mass_pos hm)).2.trans (grad_large _)
  intro t ht
  rw [← Matrix.mul_sub]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (bound_A p.N Pol hm)
    (norm_nonneg _)).trans (p.change_gradient hm ht)

lemma adj_left (hm : 0 < m) :
    Bound p.length (gradCap m) (fun t => p.Aₛ (p.mass m) * p.L t) := by
  simpa only [p.reverse,Aₛ,conjTranspose_mul,selfadjoint] using! (p.grad_right hm).reverse

lemma adj_right (hm : 0 < m) :
    Bound p.length (gradCap m) (fun t => p.L t * p.Aᵥ (p.mass m)) := by
  simpa only [p.reverse,Aᵥ,conjTranspose_mul,selfadjoint] using! (p.grad_left hm).reverse

end Probe

end ChargeLimit.VectorLoop.WindowBound
