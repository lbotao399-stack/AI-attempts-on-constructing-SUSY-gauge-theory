import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic
/-! Finite exact determinant comparison for the actual chiral overlap
split. The unitary W is a genuine equal-rank projection alignment, not
an arbitrary replacement of the physical projector. No phase claim for
a Fock sea and no positivity or invertibility of D is assumed. -/
namespace Paper
open Matrix
noncomputable section
variable {n:Type*}[Fintype n][DecidableEq n]
abbrev DMat (n:Type*) := Matrix n n ℂ
set_option maxHeartbeats 400000
theorem actualPortDetCompress432 (B W:DMat n)(hB:B*B=B):
    det (W*B+(1-B))=det (B*W*B+(1-B)):=by
  calc
    _=det (1+((W-1)*B)*B):=by
      congr 1
      rw [mul_assoc,hB]
      noncomm_ring
    _=det (1+B*((W-1)*B)):=det_one_add_mul_comm _ _
    _=_:=by
      congr 1
      rw [sub_mul,one_mul,mul_sub,hB]
      noncomm_ring

theorem actualPortOverlapDetProjection432
    (B P W:DMat n)(hB:B*B=B)(hBs:star B=B)
    (hWl:star W*W=1)(hWr:W*star W=1)
    (hP:P=W*B*star W):
    det (B*P+(1-B)*(1-P))=det (B*P*B+(1-B)):=by
  let A:=B*W*B+(1-B)
  let C:=(1-B)*W*(1-B)+B
  let D:=B*P+(1-B)*(1-P)
  let E:=B+W*(1-B)
  have hBc:(1-B)*(1-B)=1-B:=by simp [sub_mul,mul_sub,hB]
  have hcross:B*(1-B)=0:=by rw [mul_sub,mul_one,hB,sub_self]
  have hcross':(1-B)*B=0:=by rw [sub_mul,one_mul,hB,sub_self]
  have hE:det E=det C:=by
    unfold E C
    calc
      det (B+W*(1-B))=det (W*(1-B)+(1-(1-B))):=by congr 1; noncomm_ring
      _=det ((1-B)*W*(1-B)+(1-(1-B))):=actualPortDetCompress432 _ _ hBc
      _=_:=by congr 1; noncomm_ring
  have hWE:star W*E=star W*B+(1-B):=by
    unfold E
    rw [mul_add,←mul_assoc,hWl,one_mul]
  have hAs:star A=B*star W*B+(1-B):=by
    unfold A
    simp only [star_add,star_mul,hBs,star_sub,star_one]; noncomm_ring
  have hE2:det (star W*E)=det (star A):=by
    rw [hWE,hAs,actualPortDetCompress432 B (star W) hB]
  have hC:det C=det W*det (star A):=by
    rw [←hE,←hE2,←det_mul,←mul_assoc,hWr,one_mul]
  have hAC:A*C=B*W*B+(1-B)*W*(1-B):=by
    unfold A C
    rw [mul_add,add_mul,add_mul]
    have h1:B*W*B*((1-B)*W*(1-B))=0:=by
      rw [←mul_assoc,←mul_assoc,mul_assoc (B*W),hcross,mul_zero,zero_mul,zero_mul]
    have h2:B*W*B*B=B*W*B:=by rw [mul_assoc,hB]
    have h3:(1-B)*((1-B)*W*(1-B))=(1-B)*W*(1-B):=by
      rw [←mul_assoc,←mul_assoc,hBc]
    rw [h1,h2,h3,hcross']; abel
  have hPW:P*W=W*B:=by rw [hP,mul_assoc,hWl,mul_one]
  have hDW:D*W=A*C:=by
    rw [hAC]
    unfold D
    calc
      _=B*(P*W)+(1-B)*(W-P*W):=by noncomm_ring
      _=_:=by rw [hPW]; noncomm_ring
  have hGram:A*star A=B*P*B+(1-B):=by
    rw [hAs]
    unfold A
    rw [mul_add,add_mul,add_mul]
    have h1:B*W*B*(B*star W*B)=B*P*B:=by
      rw [hP,←mul_assoc,←mul_assoc,←mul_assoc,mul_assoc (B*W),hB]
      noncomm_ring
    have h2:(1-B)*(B*star W*B)=0:=by rw [←mul_assoc,←mul_assoc,hcross',zero_mul,zero_mul]
    have h3:B*W*B*(1-B)=0:=by rw [mul_assoc,hcross,mul_zero]
    rw [h1,h2,h3,hBc]; abel
  have hdetW:det W≠0:=by
    have h:=congrArg det hWr
    rw [det_mul,det_one] at h
    exact fun x=>by rw [x,zero_mul] at h; exact zero_ne_one h
  have hdet:det D*det W=det A*det C:=by
    rw [←det_mul,←det_mul,hDW]
  rw [hC] at hdet
  have he:det D=det A*det (star A):=by
    apply mul_right_cancel₀ hdetW
    calc
      det D*det W=det A*(det W*det (star A)):=hdet
      _=_:=by ring
  change det D=_
  rw [←hGram,det_mul]
  exact he
end
end Paper
#print axioms Paper.actualPortDetCompress432
#print axioms Paper.actualPortOverlapDetProjection432
