import Paper.Effective

/-! # Preservation of the axial trace under quadratic elimination

The identity is exact on singular backgrounds. A general contact matrix
is allowed so the finite algebra also applies to a subsequent step
whenever the new penalized matrix is invertible. -/

namespace Paper.Split
open Matrix
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]
variable (C D G K : Matrix n n ℂ)
variable {m : Type} [Fintype m] [DecidableEq m]
variable (Q : Matrix m n ℂ) (R : Matrix n n ℂ)

/-- The trace of a product of a self-dual and a skew-dual matrix
vanishes. Neither factor needs to be invertible. -/
theorem dual_trace (M Y : Matrix n n ℂ) (c : IsUnit C.det)
    (m : Mᵀ*C=C*M) (y : Yᵀ*C= -(C*Y)) : trace (M*Y)=0 := by
  have e : trace (M*Y)= -trace (M*Y) := by
    calc
      _ = trace ((M*Y)ᵀ*C*C⁻¹) := by rw [Matrix.mul_assoc,mul_nonsing_inv _ c,Matrix.mul_one,trace_transpose]
      _ = _ := by
        rw [transpose_mul,Matrix.mul_assoc Yᵀ,m,← Matrix.mul_assoc,y,Matrix.neg_mul,Matrix.neg_mul,
          trace_neg,trace_mul_cycle,← Matrix.mul_assoc C⁻¹,nonsing_inv_mul _ c,Matrix.one_mul,trace_mul_comm]
  apply (mul_eq_zero.mp (show (2 : ℂ)*trace (M*Y)=0 from ?_)).resolve_left (by norm_num)
  rw [two_mul,← eq_neg_iff_add_eq_zero]
  exact e

lemma inverse_dual (v : IsUnit K.det) (k : Kᵀ*C=C*K) : (K⁻¹)ᵀ*C=C*K⁻¹ := by
  calc
    _ = (K⁻¹)ᵀ*C*(K*K⁻¹) := by rw [mul_nonsing_inv _ v,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc (K⁻¹)ᵀ C K,← k,← Matrix.mul_assoc (K⁻¹)ᵀ,← transpose_mul,
      mul_nonsing_inv _ v,transpose_one,Matrix.one_mul]

/-- The contact in a previous step can be a matrix R. In the first
step R is the identity. Its commutation with the grading matters. -/
theorem axial_dual (c : IsUnit C.det)
    (d : Dᵀ*C=C*D) (k : Kᵀ*C=C*K) (g : Gᵀ*C=C*G)
    (r : Rᵀ*C=C*R) (j : R*G=G*R) (gw : G*D+D*G=2 • (D*G*R*D)) :
    trace (G*(1-R*D)*K*D)=0 := by
  let Y := D*G*(1-R*D)
  have y : Yᵀ*C=-(C*Y) := by
    have m : (1-R*D)ᵀ*C=C*(1-D*R) := by
      rw [transpose_sub,transpose_one,transpose_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,r,← Matrix.mul_assoc,d,
        Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one]
    have z : (1-D*R)*G*D = -Y := by
      unfold Y
      rw [Matrix.sub_mul,Matrix.one_mul, Matrix.mul_assoc D R,j,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one]
      rw [two_smul,add_comm (G*D)] at gw
      have t : G*D = D*G*R*D+D*G*R*D-D*G := by rw [← gw,add_comm,add_sub_cancel_right]
      rw [t]
      noncomm_ring
    unfold Y
    rw [transpose_mul,transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,d,← Matrix.mul_assoc Gᵀ,g,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,m,Matrix.mul_assoc C,Matrix.mul_assoc C,z,Matrix.mul_neg]
  have t := dual_trace C K Y c k y
  rw [trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm]
  exact t

theorem axial_trace (c : IsUnit C.det) (v : IsUnit K.det)
    (d : Dᵀ*C=C*D) (k : Kᵀ*C=C*K) (g : Gᵀ*C=C*G)
    (r : Rᵀ*C=C*R) (j : R*G=G*R) (gw : G*D+D*G=2 • (D*G*R*D)) :
    trace (G*(1-R*D)*K⁻¹*D)=0 :=
  axial_dual C D G K⁻¹ R c d (inverse_dual C K v k) g r j gw

theorem index (H : Matrix m m ℂ) (c : IsUnit C.det) (v : IsUnit K.det)
    (d : Dᵀ*C=C*D) (k : Kᵀ*C=C*K) (g : Gᵀ*C=C*G)
    (r : Rᵀ*C=C*R) (j : R*G=G*R) (gw : G*D+D*G=2 • (D*G*R*D))
    (e : K=D+Qᵀ*Q) (q : Q*G=H*Q) :
    let L := 1-Q*(K⁻¹*Qᵀ)
    trace (H*(1-(1+Q*R*Qᵀ)*L))=trace (G*(1-R*D)) := by
  intro L
  let X := K⁻¹*Qᵀ
  obtain ⟨l,_,a⟩ := equations D Q K e v
  change D*X=Qᵀ*L at l
  have m : 1-(1+Q*R*Qᵀ)*L = Q*((1-R*D)*X) := by
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.sub_mul (1 : Matrix n n ℂ),Matrix.one_mul,Matrix.mul_assoc R,l]
    rw [← sub_sub, show 1-L=Q*X from sub_sub_cancel _ _,Matrix.mul_sub Q]
    simp only [Matrix.mul_assoc]
  have p : X*Q=1-K⁻¹*D := by rw [a,sub_sub_cancel]
  have z := axial_trace C D G K R c v d k g r j gw
  rw [m,← Matrix.mul_assoc,← q,Matrix.mul_assoc,← Matrix.mul_assoc G,trace_mul_comm,
    Matrix.mul_assoc,p,Matrix.mul_sub,Matrix.mul_one,trace_sub,← Matrix.mul_assoc,z,sub_zero]
end
end Paper.Split
