import Paper.Eliminate

/-! # Zero modes and chirality after a quadratic block step

Only the penalized operator K is inverted. Both the left and right
intertwining identities survive when D and the output operator have
zero modes. The second term in the new contact matrix is forced by
the fine Ginsparg–Wilson relation. -/

namespace Paper.Split
open Matrix
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]
variable {m : Type} [Fintype m] [DecidableEq m]
variable (D : Matrix n n ℂ) (Q : Matrix m n ℂ) (K : Matrix n n ℂ)

/-- Eliminate the fine field by the two triangular equations. -/
theorem equations (e : K=D+Qᵀ*Q) (v : IsUnit K.det) :
    let X := K⁻¹*Qᵀ
    let L := 1-Q*X
    D*X = Qᵀ*L ∧ (Q*K⁻¹)*D = L*Q ∧ K⁻¹*D = 1-X*Q := by
  intro X L
  have d : D=K-Qᵀ*Q := by rw [e,add_sub_cancel_right]
  unfold L X
  rw [d,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,← Matrix.mul_assoc K,mul_nonsing_inv K v,
    Matrix.mul_sub,Matrix.mul_assoc Q K⁻¹ K,nonsing_inv_mul K v]
  simp only [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,and_self]

/-- Q sends zero modes to zero modes, with inverse X. The two return
identities hold on the kernels, including when both kernels vanish. -/
theorem modes (e : K=D+Qᵀ*Q) (v : IsUnit K.det) :
    let X := K⁻¹*Qᵀ
    let L := 1-Q*X
    (∀ z, D *ᵥ z=0 → L *ᵥ (Q *ᵥ z)=0 ∧ X *ᵥ (Q *ᵥ z)=z) ∧
    (∀ y, L *ᵥ y=0 → D *ᵥ (X *ᵥ y)=0 ∧ Q *ᵥ (X *ᵥ y)=y) := by
  intro X L
  obtain ⟨l,r,a⟩ := equations D Q K e v
  constructor
  · intro z hz
    refine ⟨by rw [mulVec_mulVec,← r,← mulVec_mulVec,hz,mulVec_zero],?_⟩
    have m := congrArg (fun A => A *ᵥ z) a
    simp only [← mulVec_mulVec,hz,mulVec_zero,sub_mulVec,one_mulVec] at m
    simpa only [X,← mulVec_mulVec] using (sub_eq_zero.mp m.symm).symm
  · intro y hy
    refine ⟨by rw [mulVec_mulVec,l,← mulVec_mulVec,hy,mulVec_zero],?_⟩
    unfold L at hy
    rw [sub_mulVec,one_mulVec,← mulVec_mulVec] at hy
    exact (sub_eq_zero.mp hy).symm

theorem symmetries (C G : Matrix n n ℂ) (F H : Matrix m m ℂ) (v : IsUnit K.det)
    (k : Kᵀ*C=C*K) (c : Q*C=F*Q) (ct : Qᵀ*F=C*Qᵀ)
    (h : star K*G=G*K) (g : Q*G=H*Q) (gt : Qᵀ*H=G*Qᵀ) (q : Qᴴ=Qᵀ) :
    let L := 1-Q*(K⁻¹*Qᵀ)
    Lᵀ*F=F*L ∧ star L*H=H*L := by
  let X := K⁻¹*Qᵀ
  have x : K*X=Qᵀ := by unfold X; rw [← Matrix.mul_assoc,mul_nonsing_inv _ v,Matrix.one_mul]
  have a : Xᵀ*C=F*(Q*K⁻¹) := by
    have b : Xᵀ*C*K=F*Q := by rw [Matrix.mul_assoc,← k,← Matrix.mul_assoc,← transpose_mul,x,transpose_transpose,c]
    rw [← Matrix.mul_assoc,← b,Matrix.mul_assoc (Xᵀ*C),mul_nonsing_inv _ v,Matrix.mul_one]
  have d : Xᴴ*G=H*(Q*K⁻¹) := by
    have b : Xᴴ*G*K=H*Q := by rw [Matrix.mul_assoc,← h,← Matrix.mul_assoc,star_eq_conjTranspose,← conjTranspose_mul,x,← q,conjTranspose_conjTranspose,g]
    rw [← Matrix.mul_assoc,← b,Matrix.mul_assoc (Xᴴ*G),mul_nonsing_inv _ v,Matrix.mul_one]
  change (1-Q*X)ᵀ*F=F*(1-Q*X) ∧ star (1-Q*X)*H=H*(1-Q*X)
  constructor
  · rw [transpose_sub,transpose_one,transpose_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      Matrix.mul_assoc,ct,← Matrix.mul_assoc,a]
    simp only [X,Matrix.mul_assoc]
  · rw [star_sub,star_one,star_eq_conjTranspose,conjTranspose_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      Matrix.mul_assoc,q,gt,← Matrix.mul_assoc,d]
    simp only [X,Matrix.mul_assoc]

/-- Each step adds a unit contact to the transported previous one. -/
theorem chiral (G R : Matrix n n ℂ) (H : Matrix m m ℂ) (e : K=D+Qᵀ*Q) (v : IsUnit K.det)
    (g : Q*G=H*Q) (gt : Qᵀ*H=G*Qᵀ)
    (gw : G*D+D*G=2 • (D*G*R*D)) :
    let L := 1-Q*(K⁻¹*Qᵀ)
    H*L+L*H=2 • (L*H*(1+Q*R*Qᵀ)*L) := by
  intro L
  let X := K⁻¹*Qᵀ
  let W := Q*K⁻¹
  obtain ⟨l,r,_⟩ := equations D Q K e v
  change D*X=Qᵀ*L at l
  change W*D=L*Q at r
  have a : Q*X=1-L := (sub_sub_cancel _ _).symm
  have b : W*Qᵀ=1-L := by unfold W; rw [Matrix.mul_assoc]; exact a
  have p : W*(G*D)*X=(1-L)*H*L := by
    rw [Matrix.mul_assoc W, Matrix.mul_assoc G,l,← Matrix.mul_assoc G,← gt,← Matrix.mul_assoc,← Matrix.mul_assoc,b]
  have t : W*(D*G)*X=L*H*(1-L) := by
    rw [← Matrix.mul_assoc W,r,Matrix.mul_assoc L,g,Matrix.mul_assoc, Matrix.mul_assoc H,a,Matrix.mul_assoc]
  have u : W*(D*G*R*D)*X=L*H*(Q*R*Qᵀ)*L := by
    rw [← Matrix.mul_assoc W,← Matrix.mul_assoc W,← Matrix.mul_assoc W,r,Matrix.mul_assoc L,g,Matrix.mul_assoc, l]
    simp only [Matrix.mul_assoc]
  have m := congrArg (fun A => W*A*X) gw
  simp only [Matrix.mul_add,Matrix.add_mul,two_smul,p,t,u] at m
  calc
    _ = (1-L)*H*L+L*H*(1-L)+2 • (L*H*L) := by noncomm_ring
    _ = _ := by rw [m]; noncomm_ring

end
end Paper.Split
