import ChargeLimit.Periodic.Shift

/-! The full derivative, with both Fourier modes, costs a single power of the period. -/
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

def linear (h : ℝ) := p.Aᵥ h * deriv p.W 0 * p.Aᵥ h

theorem linear_bound (hm : 0 < m) :
    ‖p.linear (p.mass m)‖ ≤ 32 * pointCap m * p.length := by
  have he := FiniteDet.routing p.N p.j 1
  have hr := shift_bound hm he (external p.N p.j) p.c p.i
  have hl := shift_bound hm he.rev
    (fun k => by simp only [PiLp.neg_apply,abs_neg]; exact external p.N p.j k) p.c p.i
  have hd := direction_small p.s
  rw [linear,p.slope (p.mass m)]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hd.1).trans hl)
    ((mul_le_of_le_one_left (norm_nonneg _) hd.2).trans hr)).trans_eq (by rw [length]; ring)

end Probe

end ChargeLimit.VectorLoop.WindowBound
