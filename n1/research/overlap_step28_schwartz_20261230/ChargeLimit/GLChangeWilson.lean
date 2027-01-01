import ChargeLimit.GLDilation

/-! Pulled-back plaquette Hessian has degrees two, one and zero at the three insertion orders. -/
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

lemma Change.curl (e : Change) (u : Space) (a m n : Fin 4) :
    VectorLoop.curl e.R (e.t • u) a m n = e.c * VectorLoop.curl e.r u a m n := by
  rw [VectorLoop.curl,VectorLoop.curl,wedge,wedge,e.diff_eq,e.diff_eq]
  ring

lemma Change.vertex (e : Change) (l : ℝ) (i : Fin 4) (u w : Space) (a b m n : Fin 4) :
    VectorLoop.vertex l i e.R (e.t • u) (e.t • w) a b m n =
      e.c * VectorLoop.vertex l i e.r u w a b m n := by
  simp only [VectorLoop.vertex,← smul_add,← smul_neg,e.curl,rotated,leg,transport,
    alternator,e.z_eq,star_mul',e.star_c]
  ring

lemma Change.wilson (e : Change) (l : ℝ) (i : Fin 4) :
    Scales e (VectorLoop.wilson l i) (e.c^2) := by
  constructor
  · intro u
    ext a b
    simp only [VectorLoop.wilson,bare,of_apply,faces,e.curl,star_mul',e.star_c,
      Matrix.smul_apply,smul_eq_mul,← mul_div_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  · intro u w
    have hd : e.d * e.c^2 = e.c := by rw [pow_two,← mul_assoc,e.cancel,one_mul]
    ext a b
    simp only [VectorLoop.wilson,of_apply,faces,e.vertex,hd,Matrix.smul_apply,
      smul_eq_mul,← Finset.mul_sum,mul_div_assoc]
  intro u w
  ext a b
  simp only [VectorLoop.wilson,e.sq,one_smul,of_apply,faces,seagull,legMixed,turn,phase,
    leg,transport,← smul_neg,e.z_eq]

end ChargeLimit.VectorLoop
