import ChargeLimit.GLWeight

/-! The mixed insertion is a second derivative in two independent opposite frequency amplitudes. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {p q : Fin 4}
open Complex (I)
variable {α δ x y X Y J K : ℂ}

lemma wave_mixed (α δ X Y J K : ℂ) :
    HasDerivAt (fun b => deriv (fun a => wave α δ X Y J K a b) 0)
      (α^2*X*J - Y*K - α*δ*(Y*J+K*X)) 0 := by
  have he (b : ℂ) : deriv (fun a => wave α δ X Y J K a b) 0 =
      α*X * factor α δ (b*J) (b*K) - Y * partner α δ (b*J) (b*K) :=
    (factor_diff _ _ _ _ _ _).deriv
  simp_rw [he]
  have ht := ((factor_diff α δ 0 0 J K).const_mul (α*X)).sub
    ((partner_diff α δ 0 0 J K).const_mul Y)
  simp only [add_zero,mul_zero,Complex.exp_zero,Complex.cos_zero,Complex.sin_zero,
    zero_add,one_mul,mul_one,sub_zero,factor,partner] at ht
  convert ht using 1 <;> first | rfl | ring

def multiplier (l : ℝ) (i : Fin 4) (r : ℝ) (w : Space) (m n p q : Fin 4) :=
  wave (↑l * I) (↑l * I / 2 * order p q) (turn i r w m n p q) (phase i r w m n)
    (turn i r (-w) m n p q) (phase i r (-w) m n)

def legLinear (l : ℝ) (i : Fin 4) (r : ℝ) (w : Space) (m n p q : Fin 4) :=
  (l:ℂ)*I*turn i r w m n p q - phase i r w m n * ((l:ℂ)*I/2*order p q)

theorem multiplier_first (l : ℝ) (i : Fin 4) (r : ℝ) (w : Space) (m n p q : Fin 4) :
    HasDerivAt (fun a => multiplier l i r w m n p q a 0)
      (legLinear l i r w m n p q) 0 := wave_first _ _ _ _ _ _

theorem multiplier_both (l : ℝ) (i : Fin 4) (r : ℝ) (w : Space) (m n p q : Fin 4) :
    HasDerivAt (fun b => deriv (fun a => multiplier l i r w m n p q a b) 0)
      (legMixed l i r w m n p q) 0 := by
  unfold multiplier
  convert wave_mixed _ _ _ _ _ _ using 1
  dsimp [legMixed]
  ring_nf
  simp only [Complex.I_sq]
  ring

end ChargeLimit.VectorLoop
