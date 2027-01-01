import ChargeLimit.Periodic.Numerator

/-! Divide two estimates without replacing the measured denominator by its tangent. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K L r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}
open HardStep (mode)
open Screening (circulation probe planes Plaq latticeSq)
variable {p : Plaq N} {x : Lattice N}
open BoxLaw (matterRatio)
open Thermal.Vacuum (curvature secant)
variable {T : Massless.Chart}

lemma fraction_small (N : ℕ+) (ht : |t| ≤ 1) : fraction N t ≤ 1/2 := by
  have hs : |t|^2 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
  rw [sq_abs] at hs
  linarith [fraction_le N t]

lemma lower {b B d : ℝ} (hb : 0 < B) (hh : |b - B| ≤ d * B) (hd : d ≤ 1/2) :
    B ≤ 2*b := by
  have h := mul_le_mul_of_nonneg_right hd hb.le
  linarith [abs_le.mp hh]

lemma divide {a A b B d k : ℝ} (hb : 0 < B) (hh : |b - B| ≤ d * B) (hd : d ≤ 1/2)
    (ha : |a - B * A| ≤ k * B) :
    |a/b - A| ≤ 2*(k + d * |A|) := by
  have hlo := lower hb hh hd
  have hu : 0 < b := by linarith
  have hk : 0 ≤ k := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ha) hb
  have he : 0 ≤ d := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hh) hb
  rw [div_sub' hu.ne',abs_div,abs_of_pos hu,div_le_iff₀ hu]
  calc
    _ = |a - B * A - (b - B) * A| := by ring_nf
    _ ≤ |a - B * A| + |(b - B) * A| := abs_sub _ _
    _ ≤ (k + d * |A|) * B := by
      rw [abs_mul,add_mul,mul_right_comm d]
      exact add_le_add ha (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
    _ ≤ (k + d * |A|) * (2*b) := by gcongr
    _ = _ := by ring

lemma cost_pos (hn : 1 < N.val) (e : i ≠ j) (hz : t ≠ 0) (ht : |t| ≤ 1) :
    0 < Secant.cost N i j t := by
  have hv := mul_pos (sq_pos_of_ne_zero hz) (Screening.cost_pos hn)
  have hh := lower hv (wilson_cost N e ht) (fraction_small N ht)
  linarith

end ChargeLimit.VectorLoop.WindowBound
