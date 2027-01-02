import Paper.Index

/-! # Zeros of the occupied overlap at equal rank

In the index-zero family the Gram determinant and the massless
determinant vanish together. This direction needs the rank condition.
No inverse of the massless operator is assumed. -/

namespace Paper.Occupied
open Matrix
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]

theorem zero_of_trace (Y : Matrix n n ℂ) (e : Y*Y=Y) (t : trace Y=0) : Y=0 := by
  have h : (Y.rank:ℂ)=0 := (YM.CF.Index.Section.trace_rank e).symm.trans t
  have r : Y.rank=0 := by exact_mod_cast h
  change Module.finrank ℂ (LinearMap.range (Matrix.toLin' Y)) = 0 at r
  apply Matrix.toLin'.injective
  rw [map_zero,← LinearMap.range_eq_bot,← Submodule.finrank_eq_zero]
  exact r

/-- The left inverse of the map between equally large ranges is
also a right inverse on those ranges. -/
theorem onto (P L X : Matrix n n ℂ) (p : P*P=P) (t : trace P=trace L)
    (a : P*X=X) (b : X*L=X) (c : L*X=L) : X*P=P := by
  have e : X*X=X := by
    calc X*X = X*L*X := by rw [b]
         _ = X := by rw [mul_assoc,c,b]
  have q : (P-X*P)*(P-X*P)=P-X*P := by
    rw [sub_mul,mul_sub,mul_sub,p,← mul_assoc P,a,mul_assoc X P P,p,← mul_assoc,
      mul_assoc X P X,a,e,sub_self,sub_zero]
  have d : trace (P-X*P)=0 := by
    rw [trace_sub,trace_mul_comm,a,t]
    have h := trace_mul_comm X L
    rw [b,c] at h
    exact sub_eq_zero.mpr h.symm
  exact (sub_eq_zero.mp (zero_of_trace _ q d)).symm

theorem nonsingular (P L D : Matrix n n ℂ) (p : P*P=P) (l : L*L=L)
    (t : trace P=trace L) (d : D=L*P+(1-L)*(1-P))
    (z : (L*P*L+(1-L)).det ≠ 0) : D.det ≠ 0 := by
  let H := L*P*L+(1-L)
  let X := P*L*H⁻¹*L
  have r : L*H=L*P*L := by
    unfold H
    rw [mul_add,← mul_assoc,← mul_assoc,l,mul_sub,mul_one,l,sub_self,add_zero]
  have a : P*X=X := by unfold X; rw [← mul_assoc,← mul_assoc,← mul_assoc,p]
  have b : X*L=X := by unfold X; rw [mul_assoc,l]
  have c : L*X=L := by
    unfold X
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← r,mul_assoc L H,
      mul_nonsing_inv H (isUnit_iff_ne_zero.mpr z),mul_one,l]
  have xp := onto P L X p t a b c
  have ld : L*D=L*P := by
    rw [d,mul_add,← mul_assoc,l,← mul_assoc L (1-L),mul_sub L 1 L,mul_one,l,sub_self,zero_mul,add_zero]
  have xd : X*D=P := by
    rw [d,mul_add,← mul_assoc,b,xp,← mul_assoc X (1-L),mul_sub X 1 L,mul_one,b,sub_self,zero_mul,add_zero]
  have q : (1-L)*(1+X)*D=1-L := by
    rw [mul_assoc,add_mul,one_mul,xd,sub_mul,one_mul,mul_add,ld,d]
    noncomm_ring
  have f : H = (L+(1-L*P)*((1-L)*(1+X)))*D := by
    rw [add_mul,ld,mul_assoc,q]
    unfold H
    noncomm_ring
  change H.det ≠ 0 at z
  rw [f,det_mul] at z
  exact right_ne_zero_of_mul z

end
end Paper.Occupied
