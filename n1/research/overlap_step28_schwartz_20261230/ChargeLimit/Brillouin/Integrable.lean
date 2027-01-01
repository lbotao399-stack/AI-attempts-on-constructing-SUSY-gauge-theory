import ChargeLimit.Brillouin.Integral
import ChargeLimit.Brillouin.Error

/-! Absolute integrability of the limiting free log density is part of the statement. The value assigned to log zero has no effect. -/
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

lemma in_zone : tile ⊆ VectorLoop.zone := by
  intro p hp i
  exact (subset hp i).trans (by linarith only [Real.pi_gt_three])

def major (p : Space) := 27 / ‖p‖^3

lemma major_int : IntegrableOn major tile :=
  (VectorLoop.third_integrable (by norm_num : (0:ℝ) ≤ 27)).mono_set in_zone

lemma mode_int (hm : m ∈ Icc (0:ℝ) 1) : IntegrableOn (mode m) tile := by
  have he : Continuous (value m) := by
    have hs := smooth.continuous
    unfold value MassBound.factor
    fun_prop
  refine Integrable.mono' major_int he.measurable.log.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem tile_meas,ae_restrict_of_ae VectorLoop.ae_pos] with p hp hn
  rw [Real.norm_eq_abs]
  exact (bound hm (subset hp) hn).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

def pressure (m : ℝ) := 3 * ∫ p in tile, mode m p

def finite (cut : Paper.Lattice N) (m : ℝ) := Real.log (reference cut m) / count N

theorem expression (cut : Paper.Lattice N) (hm : m ∈ Icc (0:ℝ) 1) :
    finite cut m = 3 * ∫ p in tile, mode m (pick N p) := by
  rw [sum,finite,exact_log cut hm,mul_div_assoc]
  simp only [mode,value,sample_eq]

end ChargeLimit.Brillouin
