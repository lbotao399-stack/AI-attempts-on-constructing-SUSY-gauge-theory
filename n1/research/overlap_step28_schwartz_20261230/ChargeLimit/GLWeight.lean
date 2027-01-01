import ChargeLimit.GLFace

/-! Complexified charged plaquette multiplier and its two differential rules before the amplitudes are set to zero. -/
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

def factor (α δ x y : ℂ) := Complex.exp (α*x) * (Complex.cos y - δ * Complex.sin y)
def partner (α δ x y : ℂ) := Complex.exp (α*x) * (Complex.sin y + δ * Complex.cos y)

lemma factor_diff (α δ x y X Y : ℂ) :
    HasDerivAt (fun a : ℂ => factor α δ (a*X+x) (a*Y+y))
      (α*X * factor α δ x y - Y * partner α δ x y) 0 := by
  have hx := (((hasDerivAt_id' (0:ℂ)).mul_const X).add_const x).const_mul α
  have hy := ((hasDerivAt_id' (0:ℂ)).mul_const Y).add_const y
  have ht := hx.cexp.fun_mul (hy.ccos.sub (hy.csin.const_mul δ))
  simp only [Pi.sub_apply,zero_mul,zero_add,one_mul] at ht
  unfold factor partner
  convert ht using 1 <;> first | rfl | ring

lemma partner_diff (α δ x y X Y : ℂ) :
    HasDerivAt (fun a : ℂ => partner α δ (a*X+x) (a*Y+y))
      (α*X * partner α δ x y + Y * factor α δ x y) 0 := by
  have hx := (((hasDerivAt_id' (0:ℂ)).mul_const X).add_const x).const_mul α
  have hy := ((hasDerivAt_id' (0:ℂ)).mul_const Y).add_const y
  have ht := hx.cexp.fun_mul (hy.csin.add (hy.ccos.const_mul δ))
  simp only [Pi.add_apply,zero_mul,zero_add,one_mul] at ht
  unfold partner factor
  convert ht using 1 <;> first | rfl | ring

def wave (α δ X Y J K a b : ℂ) :=
  factor α δ (a * X + b * J) (a * Y + b * K)

lemma wave_first (α δ X Y J K : ℂ) :
    HasDerivAt (fun a : ℂ => wave α δ X Y J K a 0) (α*X - Y*δ) 0 := by
  simpa [wave,partner,factor] using factor_diff α δ 0 0 X Y

end ChargeLimit.VectorLoop
