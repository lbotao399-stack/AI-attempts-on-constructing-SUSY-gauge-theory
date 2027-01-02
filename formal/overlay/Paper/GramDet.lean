import Paper.GramZero

/-! # Exact determinant identity for a single occupied compression

When the two projections have equal rank, the Gram determinant is
the determinant of D. The singular case is included. -/

namespace Paper.Occupied
open Matrix
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]

lemma corner (L A : Matrix n n ℂ) (l : L*L=L) :
    det (A*L+(1-L))=det (L*A*L+(1-L)) := by
  have u := det_one_add_mul_comm ((A-1)*L) L
  rw [mul_assoc,l,sub_mul,one_mul,mul_sub,← mul_assoc L A L,l] at u
  rwa [show A*L+(1-L)=1+(A*L-L) by abel,
    show L*A*L+(1-L)=1+(L*A*L-L) by abel]

lemma inverse_corner (P L D : Matrix n n ℂ) (p : P*P=P) (l : L*L=L)
    (d : D=L*P+(1-L)*(1-P)) (z : D.det ≠ 0) :
    (1-L)*D⁻¹*(1-L)=1-L := by
  let Q := 1-L
  have a : L*Q=0 := by unfold Q; rw [mul_sub,mul_one,l,sub_self]
  have b : Q*L=0 := by unfold Q; rw [sub_mul,one_mul,l,sub_self]
  have c : Q*Q=Q := by unfold Q; rw [sub_mul,one_mul,a,sub_zero]
  have r : D*P=L*D := by
    change D=L*P+Q*(1-P) at d
    rw [d,add_mul,mul_assoc,p,mul_assoc Q,sub_mul 1 P,one_mul,p,sub_self,mul_zero,add_zero,
      mul_add,← mul_assoc,l,← mul_assoc L Q,a,zero_mul,add_zero]
  have f : Q*D=Q*(1-P) := by
    change D=L*P+Q*(1-P) at d
    rw [d,mul_add,← mul_assoc,b,zero_mul,zero_add,← mul_assoc,c]
  have v := isUnit_iff_ne_zero.mpr z
  have k : P*D⁻¹*Q=0 := by
    have t := congrArg (fun M => D⁻¹*M*D⁻¹*Q) r
    rwa [← mul_assoc D⁻¹ D,nonsing_inv_mul D v,one_mul,mul_assoc D⁻¹ (L*D),
      mul_assoc L,mul_nonsing_inv _ v,mul_one,mul_assoc D⁻¹ L,a,mul_zero] at t
  have u : Q*D*(D⁻¹*Q)=Q := by rw [mul_assoc,← mul_assoc D D⁻¹ Q,
    mul_nonsing_inv _ v,one_mul,c]
  rwa [f,mul_assoc,sub_mul 1 P,one_mul,← mul_assoc P,k,sub_zero,← mul_assoc] at u

theorem det_eq (P L D : Matrix n n ℂ) (p : P*P=P) (l : L*L=L)
    (t : trace P=trace L) (d : D=L*P+(1-L)*(1-P)) :
    det (L*P*L+(1-L))=det D := by
  by_cases z : D.det=0
  · rw [z]
    exact by_contra fun h => nonsingular P L D p l t d h z
  have c : (1-L)*(1-L)=1-L := by
    rw [sub_mul,one_mul,mul_sub,mul_one,l,sub_self,sub_zero]
  have u := isUnit_iff_ne_zero.mpr z
  have r : L*D=L*P := by
    rw [d,mul_add,← mul_assoc,l,← mul_assoc L (1-L),mul_sub L 1 L,mul_one,l,sub_self,
      zero_mul,add_zero]
  have e : det (D⁻¹*(1-L)+(1-(1-L)))=1 := by
    rw [corner _ _ c,inverse_corner P L D p l d z,add_sub_cancel,det_one]
  have h : D*(D⁻¹*(1-L)+(1-(1-L)))=D*L+(1-L) := by
    rw [mul_add,← mul_assoc,mul_nonsing_inv _ u,one_mul,sub_sub_cancel,add_comm]
  rw [← r,← corner L D l,← h,det_mul,e,mul_one]

end
end Paper.Occupied
