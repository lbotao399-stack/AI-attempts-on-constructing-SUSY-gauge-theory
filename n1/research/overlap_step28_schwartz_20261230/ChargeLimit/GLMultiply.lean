import ChargeLimit.GLChange

/-! Scale factors at both intermediate transfers agree with the scale of the ordered product. -/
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

lemma scaled_product [Fintype B] (a b : ℂ) (M : Mat A B) (N : Mat B D) :
    (a • M) * (b • N) = (a*b) • (M*N) := by
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]

lemma Scales.mul [Fintype B] (p : Scales e P a) (q : Scales e T b) :
    Scales e (P.mul T) (a*b) := by
  constructor
  · intro u
    simp only [Jet.mul,p.base,q.base,scaled_product]
  · intro u w
    have he : a * (e.d * b) = e.d*(a*b) := by ring
    simp only [Jet.mul,← smul_add,p.base,q.base,p.hop,q.hop,scaled_product,he,mul_assoc]
  intro u w
  have h₁ : a * (e.d^2*b) = e.d^2 * (a*b) := by ring
  have h₂ : e.d^2*a*b = e.d^2 * (a*b) := by ring
  have h₃ : e.d*a*(e.d*b) = e.d^2 * (a*b) := by ring
  simp only [Jet.mul,← smul_add,← smul_sub,← smul_neg,p.base,q.base,p.hop,q.hop,
    p.both,q.both,scaled_product,h₁,h₂,h₃]

end ChargeLimit.VectorLoop
