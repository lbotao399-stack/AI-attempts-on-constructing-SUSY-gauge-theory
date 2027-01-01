import ActualPortProjectionOverlapDet432
import YM.CF.Fock.Line
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
/-! The unitary alignment required by the determinant identity is
constructed from the two *actual* finite projections of equal trace,
using the original Fock spectral diagonalization and an exact finite
permutation of their occupied index sets. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 300000

theorem actualPortCutAlign432(s t:Finset n)(hc:s.card=t.card):
    ∃ R:Op n,star R*R=1∧R*star R=1∧R*cutM s*star R=cutM t:=by
  classical
  let e:t≃s:=Finset.equivOfCardEq hc.symm
  let σ:Equiv.Perm n:=e.extendSubtype
  have hm:∀i:n,σ i∈s↔i∈t:=by
    intro i
    by_cases hi:i∈t
    · exact iff_of_true (e.extendSubtype_mem i hi) hi
    · exact iff_of_false (e.extendSubtype_not_mem i hi) hi
  let R:Op n:=σ.permMatrix ℂ
  have hl:star R*R=1:=by
    change (σ.permMatrix ℂ)ᴴ*σ.permMatrix ℂ=1
    rw [conjTranspose_permMatrix,←permMatrix_mul, mul_inv_cancel,permMatrix_one]
  have hr:R*star R=1:=by
    change σ.permMatrix ℂ*(σ.permMatrix ℂ)ᴴ=1
    rw [conjTranspose_permMatrix,←permMatrix_mul, inv_mul_cancel,permMatrix_one]
  have he:R*cutM s=cutM t*R:=by
    unfold R cutM
    ext i j
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h:σ i=j
    · rw [←h]
      by_cases hi:i∈t
      · rw [if_pos ((hm i).mpr hi),if_pos hi,mul_one,one_mul]
      · rw [if_neg (fun hh=>hi ((hm i).mp hh)),if_neg hi,mul_zero,zero_mul]
    · have hv:σ.permMatrix ℂ i j=0:=by
        simp [Equiv.Perm.permMatrix,PEquiv.toMatrix,h]
      rw [hv,zero_mul,mul_zero]
  refine ⟨R,hl,hr,?_⟩
  rw [he,mul_assoc,hr,mul_one]

theorem actualPortProjectionAlign432(B P:Op n)
    (hB:IsStarProjection B)(hP:IsStarProjection P)(ht:B.trace=P.trace):
    ∃ W:Op n,star W*W=1∧W*star W=1∧P=W*B*star W:=by
  obtain ⟨U,s,hs⟩:=spot_projection B hB
  obtain ⟨V,t,hv⟩:=spot_projection P hP
  have hc:s.card=t.card:=by
    rw [hs,hv,trace_twist,trace_twist,trace_cut,trace_cut] at ht
    exact_mod_cast ht
  obtain ⟨R,hl,hr,he⟩:=actualPortCutAlign432 s t hc
  let W:Op n:=V.val*R*star U.val
  have hul:star U.val*U.val=1:=U.property.1
  have hur:U.val*star U.val=1:=U.property.2
  have hvl:star V.val*V.val=1:=V.property.1
  have hvr:V.val*star V.val=1:=V.property.2
  have hWs:star W=U.val*star R*star V.val:=by
    unfold W
    simp only [star_mul,star_star]
    noncomm_ring
  have hleft:star W*W=1:=by
    rw [hWs]
    unfold W
    calc
      _=U.val*star R*(star V.val*V.val)*R*star U.val:=by noncomm_ring
      _=1:=by rw [hvl,mul_one,mul_assoc U.val,hl,mul_one,hur]
  have hright:W*star W=1:=by
    rw [hWs]
    unfold W
    calc
      _=V.val*R*(star U.val*U.val)*star R*star V.val:=by noncomm_ring
      _=1:=by rw [hul,mul_one,mul_assoc V.val,hr,mul_one,hvr]
  refine ⟨W,hleft,hright,?_⟩
  rw [hs,hv,hWs,twist_formula,twist_formula]
  unfold W
  symm
  calc
    _=V.val*R*(star U.val*U.val)*cutM s*(star U.val*U.val)*star R*star V.val:=by noncomm_ring
    _=V.val*(R*cutM s*star R)*star V.val:=by rw [hul,mul_one,mul_one];noncomm_ring
    _=_:=by rw [he]

theorem actualPortOverlapDetEqualRank432(B P:Op n)
    (hB:IsStarProjection B)(hP:IsStarProjection P)(ht:B.trace=P.trace):
    det (B*P+(1-B)*(1-P))=det (B*P*B+(1-B)):=by
  obtain ⟨W,hl,hr,he⟩:=actualPortProjectionAlign432 B P hB hP ht
  exact actualPortOverlapDetProjection432 B P W hB.isIdempotentElem.eq hB.isSelfAdjoint.star_eq hl hr he
end
end Paper
#print axioms Paper.actualPortCutAlign432
#print axioms Paper.actualPortProjectionAlign432
#print axioms Paper.actualPortOverlapDetEqualRank432
