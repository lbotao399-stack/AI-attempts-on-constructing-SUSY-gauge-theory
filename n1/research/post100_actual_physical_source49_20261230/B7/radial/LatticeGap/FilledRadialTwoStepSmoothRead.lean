import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
/-! Original smooth defining constant curvature radial source.
This is a linearized unit-edge integral and actual signed two-step
path order average; it is not an identity of finite clover fields. -/
noncomputable section
open scoped BigOperators
namespace LatticeGap.FilledRadialTwoStepSmoothRead

abbrev Direction := Fin 4
abbrev Curvature := Matrix Direction Direction ℂ

def step (μ : Direction) (e : ℂ) : Direction → ℂ :=
  fun i => if i=μ then e else 0

def radialEdge (B : Curvature) (y : Direction → ℂ) (ν : Direction) (e t : ℂ) : ℂ :=
  (t*e/2) * ∑ i, y i * B i ν

theorem radial_first (B : Curvature) (ν : Direction) (e t : ℂ) :
    radialEdge B 0 ν e t=0 := by simp [radialEdge]

theorem radial_second (B : Curvature) (μ ν : Direction) (e f t : ℂ) :
    radialEdge B (step μ e) ν f t = (t*f/2)*e*B μ ν := by
  simp [radialEdge,step,ite_mul,mul_assoc]

def twoPath (B : Curvature) (μ ν : Direction) (e f t : ℂ) : ℂ :=
  radialEdge B 0 μ e t+radialEdge B (step μ e) ν f t

theorem twoPath_coeff (B : Curvature) (μ ν : Direction) (e f t : ℂ) :
    twoPath B μ ν e f t=t*e*f/2*B μ ν := by
  rw [twoPath,radial_first,radial_second,zero_add]
  ring

theorem sym_path_zero (B : Curvature) (h : ∀ μ ν, B ν μ = -B μ ν)
    (μ ν : Direction) (e f t : ℂ) :
    (twoPath B μ ν e f t+twoPath B ν μ f e t)/2=0 := by
  rw [twoPath_coeff,twoPath_coeff,h μ ν]
  ring

def sign (i : Fin 2) : ℂ := if i=0 then 1 else -1

/-- The actual two directional differences carry the signs e f /4;
same average over derivative path orders, each cancels separately. -/
theorem centered_sym_read_zero (B : Curvature) (h : ∀ μ ν, B ν μ = -B μ ν)
    (μ ν : Direction) (t : ℂ) :
    ∑ i : Fin 2, ∑ j : Fin 2,
      (sign i*sign j/4)*
      ((twoPath B μ ν (sign i) (sign j) t+
        twoPath B ν μ (sign j) (sign i) t)/2) = 0 := by
  simp [sym_path_zero B h]

/-- Two single edges for the two independently differentiated spin rows
both originate at the radial root. -/
theorem gradient_pair_first_zero (B : Curvature) (μ ν : Direction)
    (e f t A C : ℂ) :
    radialEdge B 0 μ e t*A+C*radialEdge B 0 ν f t=0 := by
  simp [radial_first]

#print axioms radial_first
#print axioms radial_second
#print axioms twoPath_coeff
#print axioms sym_path_zero
#print axioms centered_sym_read_zero
#print axioms gradient_pair_first_zero
end LatticeGap.FilledRadialTwoStepSmoothRead
end
