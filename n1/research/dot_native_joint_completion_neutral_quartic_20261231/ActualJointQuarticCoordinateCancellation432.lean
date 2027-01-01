import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix
variable {J:Type*}[Fintype J]

/-- Literal bilinear contraction identity in the actual stationary
quartic coordinate change. J is the finite joint (fine-link, coarse
frame) real tangent roster. q and Qinv are to be the actual original
§9.4 completed source; the two inverse identities must be supplied
by its gauge-neutral force property. No positivity or uniform
inverse theorem is inferred from this algebra leaf. -/
theorem actualJointQuarticCoordinateCancellation432
    (q Qinv:Matrix J J ℝ)(f b:J→ℝ)(P4:ℝ)
    (hq:qᵀ=q)(hQ:Qinvᵀ=Qinv)
    (hf:q *ᵥ (Qinv *ᵥ f)=f)
    (hb:q *ᵥ (Qinv *ᵥ (q *ᵥ b))=q *ᵥ b):
    P4+dotProduct f b+(1/2:ℝ)*dotProduct b (q *ᵥ b)-
      (1/2:ℝ)*dotProduct (f+q *ᵥ b) (Qinv *ᵥ (f+q *ᵥ b))=
    P4-(1/2:ℝ)*dotProduct f (Qinv *ᵥ f):=by
  have h1:dotProduct (q *ᵥ b) (Qinv *ᵥ f)=dotProduct f b:=by
    calc
      _=dotProduct (Qinv *ᵥ f) (qᵀ *ᵥ b):=by
        rw [hq,dotProduct_comm]
      _=dotProduct b (q *ᵥ (Qinv *ᵥ f)):=
        Matrix.dotProduct_transpose_mulVec q _ _
      _=_:=by rw [hf,dotProduct_comm]
  have h2:dotProduct f (Qinv *ᵥ (q *ᵥ b))=dotProduct f b:=by
    calc
      _=dotProduct f (Qinvᵀ *ᵥ (q *ᵥ b)):=by rw [hQ]
      _=dotProduct (q *ᵥ b) (Qinv *ᵥ f):=
        Matrix.dotProduct_transpose_mulVec Qinv _ _
      _= _ := h1
  have h3:dotProduct (q *ᵥ b) (Qinv *ᵥ (q *ᵥ b))=dotProduct b (q *ᵥ b):=by
    calc
      _=dotProduct (Qinv *ᵥ (q *ᵥ b)) (qᵀ *ᵥ b):=by
        rw [hq,dotProduct_comm]
      _=dotProduct b (q *ᵥ (Qinv *ᵥ (q *ᵥ b))):=
        Matrix.dotProduct_transpose_mulVec q _ _
      _=_:=by rw [hb]
  rw [Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,h2,h1,h3]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualJointQuarticCoordinateCancellation432
