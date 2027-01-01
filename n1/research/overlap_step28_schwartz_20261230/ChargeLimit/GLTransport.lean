import ChargeLimit.GLAction
import ChargeLimit.GLRoot

/-! A lifted four-edge path is exactly the original holonomy with positive left insertions and inverse-edge right insertions. -/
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
open NormedSpace (exp)
variable {A B C D F G : Two} {f g : ℂ → Two}

def torusUnit (x : ℂ) : Twoˣ :=
  ⟨torus x,torus (-x),by rw [torus_mul,add_neg_cancel,torus_zero],
    by rw [torus_mul,neg_add_cancel,torus_zero]⟩

lemma push_link (x : ℂ) (A : Two) (t : ℂ) :
    torus x * tangent A t = tangent (acted x A) t * torus x := by
  have ht := Matrix.exp_units_conj (torusUnit x) (t • A)
  change exp (torus x * (t • A) * torus (-x)) =
    torus x * exp (t • A) * torus (-x) at ht
  rw [mul_smul_comm,smul_mul_assoc] at ht
  rw [tangent,tangent,acted,ht,mul_assoc _ (torus (-x)),torus_mul,neg_add_cancel,torus_zero,mul_one]

def prefixAngles (z : Vec) : Vec :=
  ![0,z 0,z 0 + z 1 - z 2,z 0 + z 1 - z 2 - z 3]

def path (z : Vec) (M : Legs) (t : ℂ) :=
  tangent (M 0) t * torus (z 0) * tangent (M 1) t * torus (z 1) *
  torus (-z 2) * tangent (M 2) t * torus (-z 3) * tangent (M 3) t

def lifted (z : Vec) (M : Legs) : Legs := fun p => acted (prefixAngles z p) (M p)

lemma path_eq (z : Vec) (M : Legs) (t : ℂ) :
    path z M t = chain (lifted z M) t * torus (prefixAngles z 3) := by
  have hf (A : Two) : acted 0 A = A := by simp [acted,torus_zero]
  have hs (D A : Two) (x : ℂ) :
      D * torus x * tangent A t = D * tangent (acted x A) t * torus x := by
    rw [mul_assoc,push_link,← mul_assoc]
  have ha (D : Two) (x y : ℂ) :
      D * torus x * torus y = D * torus (x+y) := by rw [mul_assoc,torus_mul]
  rw [path,hs _ (M 1),ha _ (z 0),ha,hs _ (M 2),ha,hs]
  simp [chain,lifted,prefixAngles,hf,sub_eq_add_neg]

end ChargeLimit.VectorLoop
