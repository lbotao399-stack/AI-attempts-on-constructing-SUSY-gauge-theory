import ChargeLimit.Periodic.Vector

/-! One disk for the two determinants at every period. Its radius is a constant divided by the period. -/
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

def price (m K : ℝ) := max (2 * scalarCap m) (512 * (K + completionCap m))

lemma price_pos (m K : ℝ) : 0 < price m K := by
  have hp : 0 < gradCap m := by unfold gradCap; linarith [grad_pos m]
  apply lt_of_lt_of_le _ (le_max_left _ _)
  unfold scalarCap
  positivity

lemma size_control {u : ℝ} (hu : u ≤ price m K)
    (ht : t ∈ ball (0:ℂ) ((price m K * p.length)⁻¹)) : u * (p.length * ‖t‖) < 1 := by
  have hp := price_pos m K
  have hn := p.pos
  have hs : price m K * (p.length * ‖t‖) < 1 := by
    rw [← mul_assoc,← lt_div_iff₀' (by positivity),one_div]
    exact mem_ball_zero_iff.mp ht
  exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_lt hs

lemma ghost_change (hm : 0 < m)
    (ht : t ∈ ball (0:ℂ) ((price m K * p.length)⁻¹)) :
    ‖p.Aₛ (p.mass m) * p.G (p.mass m) t * p.Aₛ (p.mass m) - 1‖ ≤ 1/2 := by
  have hs := p.size_control (le_max_left _ _) ht
  have he := ((p.stable_D hm).estimate t (by linarith)).2
  have hz : p.D (p.mass m) 0 = 1 := p.start_scalar (p.mass_pos hm)
  rw [hz] at he
  exact he.trans (by linarith)

lemma vector_change (hm : 0 < m) (hw : Bound p.length K (p.H (p.mass m)))
    (ht : t ∈ ball (0:ℂ) ((price m K * p.length)⁻¹)) :
    ‖p.Aᵥ (p.mass m) * p.Q (p.mass m) t * (p.Aᵥ (p.mass m) * p.J (p.mass m)) - 1‖ ≤ 1/2 := by
  have hs := p.size_control (le_max_right _ _) ht
  have he := ((p.stable_V hm hw).estimate t (by linarith)).2
  have hz : p.V (p.mass m) 0 * p.J (p.mass m) = 1 := p.start_vector (p.mass_pos hm)
  rw [← Matrix.mul_assoc]
  change ‖p.V (p.mass m) t * p.J (p.mass m) - 1‖ ≤ _
  rw [← hz,← Matrix.sub_mul]
  refine (l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (p.j_norm (p.mass_pos hm)) (norm_nonneg _)).trans ?_
  linarith only [he,hs]

end Probe

end ChargeLimit.VectorLoop.WindowBound
