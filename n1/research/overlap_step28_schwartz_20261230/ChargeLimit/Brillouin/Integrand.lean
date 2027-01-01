import ChargeLimit.Brillouin.Integrable

/-! A common integrable weight for the discretization error and changes of squared mass at the physical massless endpoint. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brillouin

open Matrix
open Propagator (flat fourier eigen momentum)
open FlatDet (reference)
open Bulk (count)
variable {N : ℕ+} {cut : Paper.Lattice N} {k : Paper.Lattice N} {m r t x y : ℝ}
open Annulus (index cell boxes)
open FiniteScreen (closedCube center period_pos)
open Dispersion (phase scalar)
variable {p q : Space}
open Propagator (label)
open FiniteScreen (near center_eq centers_int centers_sum)
variable {i : Fin 4} {z : ℤ}

lemma pointwise (hm : m ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hp : p ∈ tile) (hn : 0 < ‖p‖) (hq : q ∈ closedCube) (hl : ‖p‖ ≤ 3 * ‖q‖) :
    |mode m q - mode r p| ≤ (|symbol q - symbol p| + |m^2-r^2|) * major p := by
  have he := log_abs (by positivity) (floor hm hp hq hl) (floor_at hr hp)
  have hx := (abs_sub_le (value m q) (value m p) (value r p)).trans
    (add_le_add (momentum_change hm q p) (mass_change p m r))
  refine he.trans ((div_le_div_of_nonneg_right hx (by positivity : (0:ℝ) ≤ ‖p‖^3/27)).trans_eq ?_)
  rw [div_eq_mul_inv,inv_div,major]

theorem sample_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ+) {m r : ℝ},
    m ∈ Icc (0:ℝ) 1 → r ∈ Icc (0:ℝ) 1 →
    ∀ p ∈ tile, 0 < ‖p‖ →
    |mode m (pick N p) - mode r p| ≤ (K * (N.val:ℝ)⁻¹ + |m^2-r^2|) * major p := by
  obtain ⟨C,hc,h⟩ := lipschitz
  refine ⟨C*2,by positivity,?_⟩
  intro N m r hm hr p hp hn
  obtain ⟨k,hk⟩ := choice N hp
  have hq : pick N p ∈ closedCube := hk ▸ node_mem k
  refine (pointwise hm hr hp hn hq (ratio N hp)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by unfold major; positivity)
  exact add_le_add ((h _ hq _ (subset hp)).trans
    ((mul_le_mul_of_nonneg_left (error N p) hc).trans_eq (mul_assoc _ _ _).symm)) le_rfl

end ChargeLimit.Brillouin
