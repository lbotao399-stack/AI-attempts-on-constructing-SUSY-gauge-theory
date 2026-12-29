import XuGap.ActualOriginalWindowGaugeTreeLift
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {b s:Type} [Fintype b] [Fintype s] [DecidableEq s]
/-- Literal original fine transverse decomposition on the fixed
folded cut by the actual fine site Laplacian inverse. -/
def actualWindowGaugePotential (df:Matrix b s ℝ) (Li:Matrix s s ℝ) (u:b→ℝ):s→ℝ:=
  Li.mulVec (df.transpose.mulVec u)
def actualWindowGaugeTransverse (df:Matrix b s ℝ) (Li:Matrix s s ℝ) (u:b→ℝ):b→ℝ:=
  u-df.mulVec (actualWindowGaugePotential df Li u)
theorem actualWindowGaugeTransverseDecomposition (df:Matrix b s ℝ) (Li:Matrix s s ℝ)
    (hLi:(df.transpose*df)*Li=1) (u:b→ℝ):
    df.transpose.mulVec (actualWindowGaugeTransverse df Li u)=0 ∧
      actualWindowGaugeTransverse df Li u+df.mulVec (actualWindowGaugePotential df Li u)=u:=by
  constructor
  · simp only [actualWindowGaugeTransverse,actualWindowGaugePotential,Matrix.mulVec_sub,
      Matrix.mulVec_mulVec,←Matrix.mul_assoc,hLi,Matrix.one_mul,Matrix.one_mulVec,sub_self]
  · simp [actualWindowGaugeTransverse]
/-- The same inverse proves uniqueness of actual v and φ, rather
than an independent decomposition selected at each read. -/
theorem actualWindowGaugeTransverseUnique (df:Matrix b s ℝ) (Li:Matrix s s ℝ)
    (hLi:Li*(df.transpose*df)=1) (u v:b→ℝ) (φ:s→ℝ)
    (hu:u=v+df.mulVec φ) (hv:df.transpose.mulVec v=0):
    actualWindowGaugePotential df Li u=φ ∧ actualWindowGaugeTransverse df Li u=v:=by
  have hp:actualWindowGaugePotential df Li u=φ:=by
    rw [hu,actualWindowGaugePotential,Matrix.mulVec_add,hv,zero_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc,hLi,Matrix.one_mulVec]
  exact ⟨hp,by rw [actualWindowGaugeTransverse,hp,hu,add_sub_cancel_right]⟩
#print axioms actualWindowGaugeTransverseDecomposition
#print axioms actualWindowGaugeTransverseUnique
end
end XuGap
