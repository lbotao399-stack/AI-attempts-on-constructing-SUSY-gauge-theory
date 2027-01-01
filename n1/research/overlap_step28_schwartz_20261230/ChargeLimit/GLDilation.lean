import ChargeLimit.GLChange

/-! Exact dilation laws for the trigonometric lattice symbol, including the analytic values at zero radius. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {A B D : Type} {P Q : Jet A B} {T : Jet B D} {J : Jet A A} {F : Symbol A}
variable {e : Change} {a b : ℂ}

lemma Change.z_eq (e : Change) (u : Space) (i : Fin 4) :
    z e.R (e.t • u) i = z e.r u i := by
  change Complex.exp (↑(e.R * (e.t • u) i) * Complex.I) =
    Complex.exp (↑(e.r * u i) * Complex.I)
  rw [PiLp.smul_apply,smul_eq_mul,← mul_assoc,e.radius]

lemma Change.diff_eq (e : Change) (u : Space) (i : Fin 4) :
    diff e.R (e.t • u) i = e.c * diff e.r u i := by
  simp only [diff,oddPart,PiLp.smul_apply,smul_eq_mul,← mul_assoc e.R e.t,e.radius]
  have hh : (e.R:ℂ) * e.c = ↑e.r := by rw [c,← Complex.ofReal_mul,e.radius]
  push_cast
  unfold c at *
  linear_combination -(↑(u i):ℂ)^2 * (Real.sinc (e.r*u i/2):ℂ)^2 * (e.t:ℂ)/2 * hh

lemma Change.lap_eq (e : Change) (u : Space) :
    lap e.R (e.t • u) = e.t^2 * lap e.r u := by
  simp only [lap,evenPart,PiLp.smul_apply,smul_eq_mul,← mul_assoc e.R e.t,e.radius,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma Change.denom_eq (e : Change) (u : Space) :
    denom e.R e.H (e.t • u) = e.t^2 * denom e.r e.h u := by
  rw [denom,denom,e.lap_eq,e.mass,mul_add]

lemma Change.scalar (e : Change) : ScaleSymbol e scalarInv (e.d^2) := by
  intro u
  simp only [scalarInv,e.denom_eq,Complex.ofReal_mul,Complex.ofReal_pow,smul_smul,d,c,
    mul_inv,inv_pow]

end ChargeLimit.VectorLoop
