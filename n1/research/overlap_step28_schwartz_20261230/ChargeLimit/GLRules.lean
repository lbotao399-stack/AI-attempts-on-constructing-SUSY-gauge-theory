import ChargeLimit.GLChange

/-! The scalar action, adjoint and identity respect the change of chart at all transfer orders. -/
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

lemma Scales.add (p : Scales e P a) (q : Scales e Q a) : Scales e (P.add Q) a := by
  constructor <;> intros <;> simp only [Jet.add,p.base,q.base,p.hop,q.hop,p.both,q.both,smul_add]

lemma Scales.adj (p : Scales e P a) : Scales e P.adj (star a) := by
  constructor
  · intro u
    simp only [Jet.adj,p.base,conjTranspose_smul]
  · intro u w
    simp only [Jet.adj,← smul_add,← smul_neg,p.hop,conjTranspose_smul,star_mul',e.star_d]
  intro u w
  simp only [Jet.adj,p.both,conjTranspose_smul,star_mul',star_pow,e.star_d]

lemma Scales.mass (p : Scales e P a) : Scales e P.mass (e.c^2*a) := by
  constructor
  · intro u
    simp only [Jet.mass,p.base,e.cm,smul_smul]
    congr 1
    ring
  · intro u w
    simp only [Jet.mass,p.hop,e.cm,smul_smul]
    congr 1
    ring
  intro u w
  simp only [Jet.mass,p.both,e.cm,smul_smul]
  congr 1
  ring

lemma scale_unit (e : Change) (A : Type) [DecidableEq A] : Scales e (Jet.unit A) 1 := by
  constructor <;> intros <;> simp [Jet.unit]

lemma Scales.lift {P : Jet Sc Sc} (p : Scales e P a) : Scales e P.lift a := by
  constructor <;> intros <;>
    simp only [Jet.lift,p.base,p.hop,p.both,Matrix.smul_apply,smul_eq_mul,smul_smul]

end ChargeLimit.VectorLoop
