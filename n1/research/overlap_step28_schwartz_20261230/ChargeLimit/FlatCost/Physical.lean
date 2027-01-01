import ChargeLimit.FlatCost.Hopping
import ChargeLimit.FlatCost.Dirac

/-! Uniform perturbation estimates on every regular gauge field in any volume and at any choice of the four seams. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatCost

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
open scoped NNReal
variable {N : ℕ+} {cut : Paper.Lattice N} {A B C D E F X Y : FieldOp N}
  {a b c d : ℝ} {r : ℝ≥0}
open ComplexLink (Small place shift mark mark_norm Color spin)
open Relative (core)
open Force (chord)
variable {V : GaugeField N} {i : Fin 4} {W : Paper.Lattice N → Color}
  {u : Paper.Lattice N → ℝ}

open FlatGauge (distance line amount amount_nn line_nn)

def length (V : GaugeField N) : ℝ≥0 := ⟨2 * Real.sqrt (distance V),by positivity⟩

lemma length_sq (V : GaugeField N) : (length V : ℝ)^2 = 4 * distance V := by
  change (2 * Real.sqrt (distance V))^2 = _
  rw [mul_pow,Real.sq_sqrt (show 0 ≤ distance V from amount_nn V _)]
  norm_num

lemma scaled_sq (V : GaugeField N) :
    (scaled (length V):ℝ)^2 = 10^14 * distance V := by
  simp only [scaled,NNReal.coe_mul,NNReal.coe_ofNat,mul_pow,length_sq]
  ring

lemma length_axis (V : GaugeField N) (i : Fin 4) :
    ∑ x, (2 * chord (V (x,i)))^2 ≤ (length V:ℝ)^2 := by
  simp only [mul_pow,← Finset.mul_sum,length_sq]
  norm_num
  have h : line V i ≤ distance V :=
    Finset.single_le_sum (f:=line V) (fun j _ => line_nn V j) (Finset.mem_univ i)
  exact h

theorem kernel (cut : Paper.Lattice N) (V : GaugeField N) :
    Budget cut (scaled (length V)) (hermitianWilson cut V - core cut) (1/1024) := by
  rw [kernel_eq]
  exact assemble (f:=step cut V) (b:=fun i => (step cut V i)ᵀ) fun i =>
    two_ways (small_field cut V i) (shift N i) cut (length_axis V i)

theorem physical (cut : Paper.Lattice N) (hv : Paper.Regular V) :
    Budget cut (scaled (length V)) (overlap cut V - flat cut) 1153 :=
  overlap_cost hv (kernel cut V)

end ChargeLimit.FlatCost
