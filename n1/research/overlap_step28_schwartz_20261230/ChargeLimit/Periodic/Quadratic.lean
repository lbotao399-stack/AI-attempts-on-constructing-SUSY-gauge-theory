import ChargeLimit.Periodic.Linear

/-! Quadratic variation costs two powers of the period. This suffices on the common complex disk. -/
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

def squareCap (m : ℝ) := 4*wilsonCap * scalePrice m ^ 2

lemma square_pos (m : ℝ) : 0 ≤ squareCap m :=
  mul_nonneg (mul_pos (by norm_num) wilsonCap_pos).le (sq_nonneg _)

lemma quadratic (hm : 0 < m) (ht : ‖t‖ < 1) :
    ‖p.H (p.mass m) t - p.H (p.mass m) 0 - t • p.linear (p.mass m)‖ ≤
      squareCap m * (p.length * ‖t‖)^2 := by
  have ha := bound_A p.N Pol hm
  have hv : 0 ≤ scalePrice m * p.length := mul_nonneg (scale_pos hm).le p.pos.le
  have hw := p.W_disk.second ht
  rw [H,H,linear,← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.sub_mul,← Matrix.sub_mul,
    ← Matrix.mul_sub,← Matrix.mul_sub]
  refine (l2_opNorm_mul _ _).trans ?_
  have hl := mul_le_mul ha hw (norm_nonneg _) hv
  exact (mul_le_mul ((l2_opNorm_mul _ _).trans hl) ha (norm_nonneg _)
    (hl.trans' (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans_eq (by rw [length,squareCap]; ring)

def changeCap (m : ℝ) := max 32 (32 * pointCap m + squareCap m)
def faceCap (m : ℝ) := changeCap m + 1

lemma change_large (m : ℝ) : 32 ≤ changeCap m := le_max_left _ _

theorem stable_H (hm : 0 < m) : Bound p.length (faceCap m) (p.H (p.mass m)) := by
  refine Bound.make p.pos.le (le_trans (by norm_num) (change_large m)) ?_ ?_
  · exact (p.wilson_norm (p.mass_pos hm)).trans (change_large _)
  intro t ht
  have hy := mul_nonneg p.pos.le (norm_nonneg t)
  have hs := (p.quadratic hm (p.input_small ht)).trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one hy ht.le (by decide : 2 ≠ 0)) (square_pos _))
  have hl : ‖t • p.linear (p.mass m)‖ ≤ 32*pointCap m*(p.length*‖t‖) := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (p.linear_bound hm) (norm_nonneg _)).trans_eq (by ring)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hs hl).trans ?_)
  rw [add_comm,← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hy

end Probe

end ChargeLimit.VectorLoop.WindowBound
