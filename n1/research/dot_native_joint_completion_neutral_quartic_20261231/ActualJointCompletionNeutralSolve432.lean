import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix
variable {J S:Type*}[Fintype J][Fintype S]

/-- Original actual (9.22) uses the full joint gauge completion
only on a gauge-neutral force. This finite exact contraction lemma
removes that completion square after the genuine physical
qRtot=0 and L0Rtot=Gsite have been established. No selected
window inverse and no analytic/source hypothesis erased. -/
theorem actualJointCompletionNeutralSolve432
    (q:Matrix J J ℝ)(R:Matrix J S ℝ)
    (L:Matrix S J ℝ)(G:Matrix S S ℝ)(f v:J→ℝ)
    (hq:qᵀ=q)(hqr:q*R=0)(hlr:L*R=G)
    (hG:Function.Injective (fun u:S→ℝ=>Gᵀ *ᵥ u))
    (hneutral:Rᵀ *ᵥ f=0)
    (hsolve:(q+Lᵀ*L) *ᵥ v=f):
    q *ᵥ v=f:=by
  have hrq:Rᵀ*q=0:=by
    simpa [hq] using congrArg Matrix.transpose hqr
  have hrl:Rᵀ*Lᵀ=Gᵀ:=by
    simpa using congrArg Matrix.transpose hlr
  have hz:Gᵀ *ᵥ (L *ᵥ v)=0:=by
    calc
      _=((Rᵀ*Lᵀ)*L) *ᵥ v:=by rw [←hrl,Matrix.mulVec_mulVec]
      _=(Rᵀ*(q+Lᵀ*L)) *ᵥ v:=by
        rw [Matrix.mul_add,hrq,zero_add,Matrix.mul_assoc]
      _=0:=by rw [←Matrix.mulVec_mulVec,hsolve,hneutral]
  have hv:L *ᵥ v=0:=hG (by simpa using hz)
  rw [Matrix.add_mulVec,←Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero,add_zero] at hsolve
  exact hsolve

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualJointCompletionNeutralSolve432
