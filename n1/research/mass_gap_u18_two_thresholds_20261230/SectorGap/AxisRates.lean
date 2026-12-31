import SectorGap.AxisWords
import SectorGap.AxisEntry

/-!
# Normalized time-axis pairs

The weights are real. A bounded chiral constant drops out. Reflection
therefore needs only the scalar mirror factor and reality of the time
component, with no assumption on phases of the measured coefficients.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open scoped ComplexConjugate
open Point LatticeDag.Xi LatticeDag.Charges

variable {L : Type} [AddCommGroup L] [Module ℂ L] {K : Ker L}
    {a b : Fin 6} {V W : L} {z : ℂ}

def Rate (K : Ker L) (a b : Fin 6) (V W : L) (z : ℂ) : Prop :=
  Tendsto (fun d => weight d a b * entry K d V W) (𝓝[>] 0) (𝓝 z)

theorem Rate.transport {i j : Fin 6} {X Y : L} (h : Rate K a b V W z)
    (p : ∀ d, weight d a b = weight d i j)
    (q : ∀ d, 0 < d → entry K d V W = entry K d X Y) :
    Rate K i j X Y z := by
  refine Tendsto.congr' ?_ h
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [p, q d hd]

theorem weight_real (d : ℝ) (i j : Fin 6) : conj (weight d i j) = weight d i j := by
  have h (k) : conj (tag d k) = tag d k := by
    fin_cases k <;> simp [tag]
  rw [weight,map_mul,map_mul,map_pow,Complex.conj_ofReal,h,h]

theorem weight_zero (i j : Fin 6) : Tendsto (fun d => weight d i j) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun d : ℝ => d ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using t.pow 4
  refine squeeze_zero_norm' ?_ h
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with d hd he
  exact weight_bound hd he i j

theorem vanishing {c : ℂ} (h : ∀ d, 0 < d → entry K d V W = c) :
    Rate K a b V W 0 := by
  have t := (weight_zero a b).mul_const c
  rw [zero_mul] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [h d hd]

theorem Rate.flip {i j : Fin 6} (h : Rate K i j V W 0)
    (e : ∀ d, 0 < d → entry K d W V = -entry K d V W) :
    Rate K j i W V 0 := by
  have t : Tendsto (fun d => -(weight d i j * entry K d V W)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using Tendsto.neg h
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [e d hd, weight, weight,mul_neg]
  ring

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.Rate.transport
#print axioms SectorGap.AxisTest.weight_real
#print axioms SectorGap.AxisTest.weight_zero
#print axioms SectorGap.AxisTest.vanishing
#print axioms SectorGap.AxisTest.Rate.flip
