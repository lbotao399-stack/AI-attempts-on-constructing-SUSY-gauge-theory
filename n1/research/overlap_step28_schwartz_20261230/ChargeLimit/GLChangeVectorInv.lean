import ChargeLimit.GLDilation

/-! The longitudinal and transverse denominators scale quadratically and the full free vector inverse has degree minus two. -/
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

lemma Change.ratio (e : Change) (u : Space) :
    fraction e.R e.H (e.t • u) = fraction e.r e.h u := by
  rw [fraction,fraction,e.mass,e.denom_eq,mul_div_mul_left _ _ (pow_ne_zero 2 e.nz)]

lemma Change.trans (e : Change) (u : Space) :
    transverse e.R e.H (e.t • u) = e.t^2 * transverse e.r e.h u := by
  rw [transverse,transverse,e.lap_eq,e.mass,e.ratio,mul_assoc,mul_add]

lemma Change.long (e : Change) (u : Space) :
    longitudinal e.R e.H (e.t • u) = longitudinal e.r e.h u := by
  rw [longitudinal,longitudinal,e.ratio]

lemma Change.par (e : Change) (u : Space) :
    parallelMass e.R e.H (e.t • u) = e.t^2 * parallelMass e.r e.h u := by
  rw [parallelMass,parallelMass,e.trans,e.long,e.lap_eq]
  ring

lemma Change.projector (e : Change) (u : Space) :
    outer e.R (e.t • u) = e.c^2 • outer e.r u := by
  ext a b
  simp only [outer,of_apply,e.diff_eq,star_mul',e.star_c,Matrix.smul_apply,smul_eq_mul]
  ring

lemma Change.free (e : Change) : ScaleSymbol e vectorInv (e.d^2) := by
  intro u
  have hh (a b : ℂ) : a / (e.c^2 * b) * e.c^2 = a / b := by
    rw [mul_comm (e.c^2) b,← div_div,div_mul_cancel₀ _ (pow_ne_zero 2 e.cn)]
  simp only [vectorInv,e.trans,e.long,e.par,e.projector,Complex.ofReal_mul,
    Complex.ofReal_pow,show (e.t:ℂ) = e.c from rfl,smul_smul,hh,d,mul_inv,inv_pow]

end ChargeLimit.VectorLoop
