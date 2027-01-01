import ChargeLimit.GLDilation
import ChargeLimit.GLRules
import ChargeLimit.GLMultiply

/-! Gradient degree one and massive ghost degree two. The mixed gradient scales inversely. -/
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

lemma Change.gradient (e : Change) (l : ℝ) (i : Fin 4) : Scales e (grad l i) e.c := by
  constructor
  · intro u
    ext m n
    simp only [grad,of_apply,Matrix.smul_apply,smul_eq_mul,e.diff_eq,mul_neg]
  · intro u w
    ext m n
    simp only [grad,of_apply,e.cancel,one_smul,e.z_eq]
  intro u w
  have hd : e.d^2 * e.c * ↑e.r = ↑e.R := by
    rw [← e.radius,Complex.ofReal_mul,show (e.t:ℂ) = e.c from rfl,
      show e.d^2 * e.c * (↑e.R * e.c) = ↑e.R * (e.d^2*e.c^2) by ring,
      e.sq,mul_one]
  ext m n
  simp only [grad,of_apply,e.z_eq,Matrix.smul_apply,smul_eq_mul,← mul_assoc,hd]

lemma Change.ghost_law (e : Change) (l : ℝ) (i : Fin 4) :
    Scales e (ghost l i) (e.c^2) := by
  have hp := e.gradient l i
  have ha := hp.adj.mul hp
  have hb := (scale_unit e Sc).mass
  rw [e.star_c,← pow_two] at ha
  rw [mul_one] at hb
  exact ha.add hb

end ChargeLimit.VectorLoop
