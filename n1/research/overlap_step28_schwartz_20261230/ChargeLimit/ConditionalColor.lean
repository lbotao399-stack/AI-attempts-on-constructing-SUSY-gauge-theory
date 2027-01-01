import ChargeLimit.ConditionalLoop
import ChargeLimit.CloverGauge

/-! Simultaneous rotations cancel the four-plaquette color at every background on the cold slice. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

open Matrix
open Clover (color loop ori)

lemma pauli_zero (a : Fin 3) : trace (pauli a) = 0 := by
  fin_cases a <;> simp [pauli,trace_fin_two]

lemma rotated_color (r g : SU2) (a : Fin 3) :
    color (r*g*r⁻¹) a = trace (inward r (pauli a) * g.val) / (2*Complex.I) := by
  change trace (pauli a * (r.val * g.val * (r⁻¹).val)) / _ = _
  rw [trace_mul_cycle',← mul_assoc,← mul_assoc,inward]

lemma color_sum (g : SU2) (a : Fin 3) :
    color (1*g*1⁻¹) a + color (quarter 0*g*(quarter 0)⁻¹) a +
    color (quarter 1*g*(quarter 1)⁻¹) a + color (quarter 2*g*(quarter 2)⁻¹) a = 0 := by
  simp only [rotated_color,← add_div,← trace_add,← add_mul,twirl (pauli_zero a),
    zero_mul,trace_zero,zero_div]

lemma balanced_clover (x : Lattice N) (i j : Fin 4) (a : Fin 3) (L : ℂ →L[ℝ] ℝ) :
    Balanced (fun X => L (clover x i j a X)) := by
  intro F
  simp only [base,clover_eq,base_twist,rotate,Clover.strength,Clover.curvature,
    Clover.loop_gauge,← map_add,← mul_add,← Finset.sum_add_distrib,color_sum,
    mul_zero,Finset.sum_const_zero,map_zero]

end Model

end ChargeLimit.Thermal
