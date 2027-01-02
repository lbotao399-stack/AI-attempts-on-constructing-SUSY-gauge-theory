import Paper.Split

/-! # Deterministic projection of a quadratic gluino

Here Q has orthonormal real rows. K acts as the identity on the lifted
coarse variables and as the compression of D on the discarded variables.
Only K has to be invertible. -/

namespace Paper.Compression
open Matrix Split
noncomputable section
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable (Q : Matrix m n ℂ) (B D K : Matrix n n ℂ)

/-- The projection onto the variables removed by Q. -/
theorem projection (q : Q*Qᵀ=1) (b : B=1-Qᵀ*Q) :
    Bᵀ=B ∧ B*B=B ∧ Q*B=0 ∧ B*Qᵀ=0 ∧ B+Qᵀ*Q=1 := by
  have r : Q*B=0 := by rw [b,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,q,Matrix.one_mul,sub_self]
  have t : Bᵀ=B := by rw [b,transpose_sub,transpose_one,transpose_mul,transpose_transpose]
  have l := congrArg Matrix.transpose r
  rw [transpose_mul,t,transpose_zero] at l
  have m : B*B=B := by
    calc
      _ = (1-Qᵀ*Q)*B := by rw [← b]
      _ = _ := by rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,r,Matrix.mul_zero,sub_zero]
  exact ⟨t,m,r,l,by rw [b,sub_add_cancel]⟩

/-- X lifts a coarse vector to a stationary fine field. Its coarse
coordinate is unchanged and D X has no discarded component. -/
theorem lift (q : Q*Qᵀ=1) (b : B=1-Qᵀ*Q) (e : K=B*D*B+Qᵀ*Q) (u : IsUnit K.det) :
    let X := Qᵀ-K⁻¹*(B*D*Qᵀ)
    Q*X=1 ∧ D*X=Qᵀ*(Q*D*X) ∧ K⁻¹*B*D=1-X*Q := by
  intro X
  obtain ⟨_,_,r,l,f⟩ := projection Q B q b
  have h : Q*K=Q := by
    rw [e,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,r,Matrix.zero_mul,Matrix.zero_mul,zero_add,← Matrix.mul_assoc,q,Matrix.one_mul]
  have a : Q*K⁻¹=Q := by
    calc
      _ = (Q*K)*K⁻¹ := by rw [h]
      _ = Q := by rw [Matrix.mul_assoc,mul_nonsing_inv _ u,Matrix.mul_one]
  have x : Q*X=1 := by
    unfold X
    rw [Matrix.mul_sub,q,← Matrix.mul_assoc,a,← Matrix.mul_assoc,← Matrix.mul_assoc,r,Matrix.zero_mul,Matrix.zero_mul,sub_zero]
  have y : K*X=Qᵀ-B*D*Qᵀ := by
    have k : K*Qᵀ=Qᵀ := by rw [e,Matrix.add_mul,Matrix.mul_assoc,l,Matrix.mul_zero,zero_add,Matrix.mul_assoc,q,Matrix.mul_one]
    unfold X
    rw [Matrix.mul_sub,k,← Matrix.mul_assoc,mul_nonsing_inv _ u,Matrix.one_mul]
  have z : B*D*X=0 := by
    have i : B*X=X-Qᵀ := by rw [b,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,x,Matrix.mul_one]
    rw [e,Matrix.add_mul,Matrix.mul_assoc (B*D),i,Matrix.mul_sub,Matrix.mul_assoc Qᵀ,x,Matrix.mul_one] at y
    calc
      _ = (B*D*X-B*D*Qᵀ+Qᵀ) - (Qᵀ-B*D*Qᵀ) := by abel
      _ = 0 := by rw [y,sub_self]
  refine ⟨x,?_,?_⟩
  · rw [b,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc Qᵀ] at z
    simpa only [Matrix.mul_assoc] using (sub_eq_zero.mp z)
  · have m : B*D=K*(1-X*Q) := by
      rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,y,Matrix.sub_mul,e]
      symm
      calc
        _ = B*D*B+B*D*Qᵀ*Q := by abel
        _ = B*D := by rw [Matrix.mul_assoc (B*D),← Matrix.mul_add,f,Matrix.mul_one]
    rw [Matrix.mul_assoc,m,← Matrix.mul_assoc,nonsing_inv_mul _ u,Matrix.one_mul]

/-- Restricting Q to the zero modes is a bijection even though the
Dirac operator and its compression can both be singular. -/
theorem modes (q : Q*Qᵀ=1) (b : B=1-Qᵀ*Q) (e : K=B*D*B+Qᵀ*Q) (u : IsUnit K.det) :
    let X := Qᵀ-K⁻¹*(B*D*Qᵀ)
    let L := Q*D*X
    (∀ z, D *ᵥ z=0 → L *ᵥ (Q *ᵥ z)=0 ∧ X *ᵥ (Q *ᵥ z)=z) ∧
    (∀ y, L *ᵥ y=0 → D *ᵥ (X *ᵥ y)=0 ∧ Q *ᵥ (X *ᵥ y)=y) := by
  intro X L
  obtain ⟨x,y,k⟩ := lift Q B D K q b e u
  constructor
  · intro v h
    have t := congrArg (fun A => A *ᵥ v) k
    rw [← mulVec_mulVec,h,mulVec_zero,sub_mulVec,one_mulVec,← mulVec_mulVec] at t
    have w : X *ᵥ (Q *ᵥ v) = v := (sub_eq_zero.mp t.symm).symm
    unfold L
    rw [← mulVec_mulVec,w,← mulVec_mulVec,h,mulVec_zero]
    exact ⟨rfl,rfl⟩
  · intro v h
    rw [mulVec_mulVec,y,← mulVec_mulVec,h,mulVec_zero,mulVec_mulVec,x,one_mulVec]
    exact ⟨rfl,rfl⟩

end
end Paper.Compression
