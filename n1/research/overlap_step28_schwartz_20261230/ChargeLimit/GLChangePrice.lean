import ChargeLimit.GLChangeVectorInv
import ChargeLimit.GLChangeCompletion

/-! The neutral pair of opposite transfers costs two powers of the scale in the mixed trace. -/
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

lemma Scales.price [Fintype A] (p : Scales e J (e.c^2)) (f : ScaleSymbol e F (e.d^2))
    (u w : Space) :
    VectorLoop.price J F e.R e.H (e.t • u) (e.t • w) =
      e.d^2 * VectorLoop.price J F e.r e.h u w := by
  have h₁ : e.d * e.c^2 = e.c := by rw [pow_two,← mul_assoc,e.cancel,one_mul]
  have h₂ : e.d^2 * e.c * e.d^2 * e.c = e.d^2 := by
    rw [show e.d^2 * e.c * e.d^2 * e.c = e.d^2 * (e.d^2 * e.c^2) by ring,e.sq,mul_one]
  unfold ScaleSymbol at f
  simp only [VectorLoop.price,contact,bubble,← smul_add,← smul_neg,p.both,p.hop,
    e.sq,h₁,f,scaled_product,h₂,mul_one,trace_smul,smul_eq_mul,mul_sub]

lemma Change.charged_eq (e : Change) (l : ℝ) (i : Fin 4) (u w : Space) :
    charged l i e.R e.H (e.t • u) (e.t • w) = (e.t⁻¹)^2 * charged l i e.r e.h u w := by
  rw [charged,charged,(e.vector_law l i).price e.free,(e.ghost_law l i).price e.scalar,
    mul_div_assoc,← mul_sub,d,c,← Complex.ofReal_inv,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem Change.total_eq (e : Change) (i j : Fin 4) (u : Space) (s : ℝ) :
    total i j e.R e.H (e.t • u) (e.t * s) = (e.t⁻¹)^2 * total i j e.r e.h u s := by
  simp only [total,mul_smul,e.charged_eq,Finset.mul_sum]

end ChargeLimit.VectorLoop
