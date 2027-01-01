import ChargeLimit.Brillouin.Round
import ChargeLimit.GLTail

/-! Exact quadrature as an integral on a fixed tile. This identity needs no continuity, even at zero mass. -/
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

def spread (N : ℕ+) (f : Space → ℝ) :=
  (boxes N).indicator (fun p => f ((N.val:ℝ)⁻¹ • center p))

lemma spread_int (N : ℕ+) (f : Space → ℝ) : Integrable (spread N f) :=
  (centers_int (fun p => f ((N.val:ℝ)⁻¹ • p)) N).integrable_indicator (Annulus.boxes_meas _)

lemma spread_sum (N : ℕ+) (f : Space → ℝ) :
    (∫ p, spread N f p) = ∑ k : Paper.Lattice N, f (node k) := by
  rw [spread,integral_indicator (Annulus.boxes_meas N)]
  exact centers_sum (fun p => f ((N.val:ℝ)⁻¹ • p)) N

lemma scale_eq (N : ℕ+) (f : Space → ℝ) :
    VectorLoop.scaled N.val (fun p => spread N f (p + offset N)) =
      fun p => (count N:ℝ) * tile.indicator (fun q => f (pick N q)) p := by
  funext p
  rw [VectorLoop.scaled,spread,← place,count,Nat.cast_pow]
  simp only [Set.indicator,tile_eq,pick]

lemma integrable_pick (N : ℕ+) (f : Space → ℝ) : IntegrableOn (fun p => f (pick N p)) tile := by
  have hh := VectorLoop.scaled_int ((spread_int N f).comp_add_right (offset N)) (period_pos N)
  rw [scale_eq] at hh
  have hu := hh.const_mul ((count N:ℝ)⁻¹)
  simp only [inv_mul_cancel_left₀ (Bulk.Vpos N).ne'] at hu
  exact (integrable_indicator_iff tile_meas).mp hu

theorem sum (N : ℕ+) (f : Space → ℝ) :
    (∫ p in tile, f (pick N p)) =
      (∑ k : Paper.Lattice N, f (node k)) / (count N:ℝ) := by
  have hh := VectorLoop.scaled_integral (period_pos N) (fun p => spread N f (p + offset N))
  rw [scale_eq,integral_const_mul,integral_indicator tile_meas,integral_add_right_eq_self,
    spread_sum] at hh
  exact (eq_div_iff (Bulk.Vpos _).ne').mpr ((mul_comm _ _).trans hh)

end ChargeLimit.Brillouin
