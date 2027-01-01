import ChargeLimit.ConditionalMark
import ChargeLimit.ScoreForce

/-! The left and right positive generator velocities on arbitrary fine backgrounds. -/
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

open Equation (spot)
open Adapter (legacy)
open Tree (pulse)
variable {g : Fields N → ℝ} (r : Bool) (e : Edge N) (a : Fin 3)

def side (r : Bool) (J X : Fields N) := if r then X * J else J * X

def pulsePath (t : ℝ) : Fields N := point (legacy r e a t 1)

def pulseMatrix : Fields N := velocityMatrix (Tree.pulse (spot r e) a)

lemma legacy_mul (t : ℝ) (U : GaugeField (N*2)) :
    legacy r e a t U =
      if r then U * legacy r e a t 1 else legacy r e a t 1 * U := by
  funext i
  cases r <;> simp only [Bool.false_eq_true,↓reduceIte,Adapter.outgoing,Adapter.incoming,
    Pi.mul_apply,Pi.one_apply,one_mul,mul_one]
  · by_cases h : i = spot false e <;> simp [h]
  by_cases h : i = spot true e <;> simp [h]

lemma legacy_point (t : ℝ) (U : GaugeField (N*2)) :
    point (legacy r e a t U) = side r (pulsePath r e a t) (point U) := by
  rw [legacy_mul]
  cases r <;> rfl

lemma pulse_zero : pulsePath r e a 0 = 1 := by
  rw [pulsePath,Tree.no_turn]
  rfl

lemma pulse_velocity : HasDerivAt (pulsePath r e a) (pulseMatrix r e a) 0 := by
  refine hasDerivAt_pi.mpr (fun i => ?_)
  exact (Tree.pulse_tangent r e a i.1 i.2).matrix

lemma side_deriv {J : ℝ → Fields N} {Z : Fields N} (X : Fields N) (h : HasDerivAt J Z 0) :
    HasDerivAt (fun t => side r (J t) X) (side r Z X) 0 := by
  cases r
  · exact h.mul_const X
  exact h.const_mul X

lemma side_one (X : Fields N) : side r 1 X = X := by cases r <;> simp [side]

def strike (g : Fields N → ℝ) (X : Fields N) :=
  fderiv ℝ g X (side r (pulseMatrix r e a) X)

lemma strike_deriv (hg : ContDiff ℝ 2 g) (U : GaugeField (N*2)) :
    HasDerivAt (fun t => g (point (legacy r e a t U))) (strike r e a g (point U)) 0 := by
  have h := side_deriv r (point U) (pulse_velocity r e a)
  have he := ((hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _ h)
  simp only [pulse_zero,side_one,Function.comp_def] at he
  simp only [legacy_point]
  exact he

end Model

end ChargeLimit.Thermal
