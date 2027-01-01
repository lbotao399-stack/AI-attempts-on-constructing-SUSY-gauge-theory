import ChargeLimit.GLChangePrice

/-! Two momentum derivatives supply two more inverse powers. The mass reflection holds before differentiation. -/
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

lemma scaled_quad (f : ℝ → ℝ) (a b : ℝ) :
    Screening.quad (fun s => a * f (b*s)) = a * b^2 * Screening.quad f := by
  have he (g : ℝ → ℝ) : deriv (fun t => g (b*t)) = fun t => b * deriv g (b*t) :=
    funext fun t => deriv_comp_mul_left b g t
  simp only [Screening.quad,deriv_const_mul_field',he,mul_zero,smul_eq_mul]
  ring

theorem Change.coefficient (e : Change) (i j : Fin 4) (u : Space) :
    VectorLoop.coefficient i j e.R e.H (e.t • u) =
      VectorLoop.coefficient i j e.r e.h u / e.t^4 := by
  have he : total i j e.R e.H (e.t • u) =
      fun s => (e.t⁻¹)^2 * total i j e.r e.h u (e.t⁻¹*s) := by
    funext s
    rw [← e.total_eq,mul_inv_cancel_left₀ e.nz]
  rw [VectorLoop.coefficient,he,scaled_quad,VectorLoop.coefficient,div_eq_mul_inv,← inv_pow]
  ring

theorem raw_entry (hr : r ≠ 0) (i j : Fin 4) (h : ℝ) (u : Space) :
    Screening.quad (total i j 1 (r*h) (r • u)) = coefficient i j r h u / r^4 :=
  (Change.raw hr h).coefficient i j u

theorem mass_even (i j : Fin 4) (r h : ℝ) (u : Space) :
    coefficient i j r (-h) u = coefficient i j r h u := by
  simpa only [Change.reflect,one_smul,one_pow,div_one] using
    (Change.reflect r h).coefficient i j u

end ChargeLimit.VectorLoop
