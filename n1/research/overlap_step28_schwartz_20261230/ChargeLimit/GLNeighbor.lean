import ChargeLimit.GLRoot
import ChargeLimit.GLFace

/-! Gradient variations from the same Cartan link as the action, using the true outgoing phase. -/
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

def neighbor (l : ℝ) (i : Fin 4) (r : ℝ) (u : Space) (a : Fin 4) (x y : ℂ) :=
  1 - Complex.exp ((l:ℂ)*I * ((x+y)*inc a i)) * z r u a

lemma neighbor_action (c : Root) (i : Fin 4) (r : ℝ) (u : Space) (a : Fin 4) (x y : ℂ) :
    rightColor c - z r u a • acted ((x+y)*inc a i) (rightColor c) =
      neighbor (charge c) i r u a x y • rightColor c := by
  rw [acted_right,smul_smul,neighbor,sub_smul,one_smul,mul_comm (z r u a)]

lemma neighbor_diff (l : ℝ) (i : Fin 4) (r : ℝ) (u : Space) (a : Fin 4) (y : ℂ) :
    HasDerivAt (fun x => neighbor l i r u a x y)
      (-(Complex.exp ((l:ℂ)*I * (y*inc a i)) * ((l:ℂ)*I*inc a i) * z r u a)) 0 := by
  have he := ((((hasDerivAt_id' (0:ℂ)).add_const y).mul_const (inc a i)).const_mul
    ((l:ℂ)*I)).cexp
  simpa only [neighbor,zero_add,one_mul] using (he.mul_const (z r u a)).const_sub 1

lemma neighbor_first (l : ℝ) (i : Fin 4) (r h : ℝ) (u w : Space) (a : Fin 4) :
    HasDerivAt (fun x => neighbor l i r u a x 0)
      ((grad l i).hop r h u w a ()) 0 := by
  simpa [grad] using neighbor_diff l i r u a 0

lemma neighbor_both (l : ℝ) (i : Fin 4) (r h : ℝ) (u w : Space) (a : Fin 4) :
    (r:ℂ) * deriv (fun y => deriv (fun x => neighbor l i r u a x y) 0) 0 =
      (grad l i).both r h u w a () := by
  simp_rw [fun y => (neighbor_diff l i r u a y).deriv]
  have he := (((hasDerivAt_id' (0:ℂ)).mul_const (inc a i)).const_mul ((l:ℂ)*I)).cexp
  have ht := ((he.mul_const ((l:ℂ)*I*inc a i)).mul_const (z r u a)).neg.deriv
  simp only [Pi.neg_def] at ht
  rw [ht]
  by_cases ha : a = i
  · simp [grad,inc,ha]
    ring_nf
    simp
  simp [grad,inc,ha]

end ChargeLimit.VectorLoop
