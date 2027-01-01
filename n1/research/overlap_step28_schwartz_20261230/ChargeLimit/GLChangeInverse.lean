import ChargeLimit.GLMultiply

/-! Covariance of the genuine inverse vertices through the mixed order, including the two possible orders of the transfers. -/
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
variable [Fintype A]

lemma Scales.inverse_hop (p : Scales e J a) (f : ScaleSymbol e F b) (h : a*b = 1)
    (u w : Space) :
    inverseHop J F e.R e.H (e.t • u) (e.t • w) =
      (e.d*b) • inverseHop J F e.r e.h u w := by
  have hx : b * (e.d*a) * b = e.d*b := by
    linear_combination b*e.d*h
  unfold ScaleSymbol at f
  simp only [inverseHop,← smul_add,p.hop,f,scaled_product,hx,smul_neg]

lemma Scales.inverse (p : Scales e J a) (f : ScaleSymbol e F b) (h : a*b = 1) :
    Scales e (inverseJet J F) b := by
  refine ⟨f,p.inverse_hop f h,?_⟩
  intro u w
  have hx : e.d^2*a*b = e.d^2 := by rw [mul_assoc,h,mul_one]
  have hy : e.d*a*(e.d*b) = e.d^2 := by linear_combination e.d^2*h
  unfold ScaleSymbol at f
  simp only [inverseJet,← smul_add,← smul_sub,← smul_neg,p.both,p.hop,f,p.inverse_hop f h]
  simp only [← smul_add,scaled_product,hx,hy,show b * e.d^2 = e.d^2 * b from mul_comm _ _,smul_neg]

end ChargeLimit.VectorLoop
