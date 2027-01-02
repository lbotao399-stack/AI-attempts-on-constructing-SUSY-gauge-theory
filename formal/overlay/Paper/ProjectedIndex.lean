import Paper.Compression
import Paper.SchurIndex

/-! # Axial identity for the deterministic quadratic output

No unit contact is added here. The contact is the compression of
the old one. The proof uses neither the inverse of the original
overlap matrix nor a choice of basis of its kernel. -/

namespace Paper.Compression
open Matrix
noncomputable section
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable (Q : Matrix m n ℂ) (C D G R : Matrix n n ℂ) (F H : Matrix m m ℂ)
variable (X : Matrix n m ℂ) (L : Matrix m m ℂ)

omit [DecidableEq n] in
theorem symmetries (x : Q*X=1) (y : D*X=Qᵀ*L) (q : Qᴴ=Qᵀ)
    (a : Q*C=F*Q) (t : Qᵀ*F=C*Qᵀ) (g : Q*G=H*Q) (h : Qᵀ*H=G*Qᵀ)
    (d : Dᵀ*C=C*D) (j : star D*G=G*D) :
    Lᵀ*F=F*L ∧ star L*H=H*L := by
  have w : Xᵀ*Qᵀ=1 := by rw [← transpose_mul,x,transpose_one]
  have v : Xᴴ*Qᵀ=1 := by rw [← q,← conjTranspose_mul,x,conjTranspose_one]
  constructor
  · calc
      _ = Xᵀ*C*D*X := by
        rw [Matrix.mul_assoc Xᵀ C D,← d,← Matrix.mul_assoc Xᵀ,← transpose_mul,y,transpose_mul,
          transpose_transpose,Matrix.mul_assoc Lᵀ,a,Matrix.mul_assoc Lᵀ,Matrix.mul_assoc F,x,Matrix.mul_one]
      _ = _ := by rw [Matrix.mul_assoc,y,← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ,← t,← Matrix.mul_assoc Xᵀ,w,Matrix.one_mul]
  · rw [star_eq_conjTranspose] at j ⊢
    calc
      _ = Xᴴ*G*D*X := by
        rw [Matrix.mul_assoc Xᴴ G D,← j,← Matrix.mul_assoc Xᴴ,← conjTranspose_mul,y,conjTranspose_mul,
          ← q,conjTranspose_conjTranspose,Matrix.mul_assoc Lᴴ,g,Matrix.mul_assoc Lᴴ,Matrix.mul_assoc H,x,Matrix.mul_one]
      _ = _ := by rw [Matrix.mul_assoc,y,← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ,← h,← Matrix.mul_assoc Xᴴ,v,Matrix.one_mul]

omit [DecidableEq n] in
/-- The Ginsparg–Wilson contact after imposing the constraint exactly. -/
theorem chiral (x : Q*X=1) (y : D*X=Qᵀ*L)
    (c : IsUnit F.det) (a : Q*C=F*Q) (t : Qᵀ*F=C*Qᵀ) (g : Q*G=H*Q) (h : Qᵀ*H=G*Qᵀ)
    (d : Dᵀ*C=C*D) (s : Lᵀ*F=F*L) (gw : G*D+D*G=2 • (D*G*R*D)) :
    H*L+L*H=2 • (L*H*(Q*R*Qᵀ)*L) := by
  let W := F⁻¹*(Xᵀ*C)
  have z : W*Qᵀ=1 := by
    rw [show W=F⁻¹*(Xᵀ*C) from rfl,Matrix.mul_assoc,Matrix.mul_assoc Xᵀ,← t,← Matrix.mul_assoc Xᵀ,
      ← transpose_mul,x,transpose_one,Matrix.one_mul,nonsing_inv_mul _ c]
  have w : W*D=L*Q := by
    unfold W
    rw [Matrix.mul_assoc,Matrix.mul_assoc Xᵀ,← d,← Matrix.mul_assoc Xᵀ,← transpose_mul,y,transpose_mul,
      transpose_transpose,Matrix.mul_assoc Lᵀ,a,← Matrix.mul_assoc Lᵀ,s,← Matrix.mul_assoc,← Matrix.mul_assoc,
      nonsing_inv_mul _ c,Matrix.one_mul]
  have p : W*(G*D)*X=H*L := by
    rw [Matrix.mul_assoc W,Matrix.mul_assoc G,y,← Matrix.mul_assoc G,← h,Matrix.mul_assoc Qᵀ,← Matrix.mul_assoc W,z,Matrix.one_mul]
  have k : W*(D*G)*X=L*H := by
    rw [← Matrix.mul_assoc W,w,Matrix.mul_assoc L,g,Matrix.mul_assoc L,Matrix.mul_assoc H,x,Matrix.mul_one]
  have u : W*(D*G*R*D)*X=L*H*(Q*R*Qᵀ)*L := by
    rw [← Matrix.mul_assoc W,← Matrix.mul_assoc W,← Matrix.mul_assoc W,w,Matrix.mul_assoc L,g,Matrix.mul_assoc,y]
    simp only [Matrix.mul_assoc]
  have e := congrArg (fun A => W*A*X) gw
  simp only [Matrix.mul_add,Matrix.add_mul,two_smul,p,k,u] at e
  exact e.trans (two_smul _ _).symm

variable (B K : Matrix n n ℂ)

private lemma dual (q : Q*Qᵀ=1) (b : B=1-Qᵀ*Q) (e : K=B*D*B+Qᵀ*Q)
    (u : IsUnit K.det) (a : Q*C=F*Q) (t : Qᵀ*F=C*Qᵀ) (d : Dᵀ*C=C*D) :
    (K⁻¹*B)ᵀ*C=C*(K⁻¹*B) := by
  obtain ⟨bt,bb,l,r,_⟩ := projection Q B q b
  have bc : B*C=C*B := by
    rw [b,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,a,← Matrix.mul_assoc,t,Matrix.mul_assoc]
  have k : Kᵀ*C=C*K := by
    rw [e,transpose_add,transpose_mul,transpose_mul,transpose_mul,transpose_transpose,bt,Matrix.add_mul,
      Matrix.mul_add,Matrix.mul_assoc B _ C,Matrix.mul_assoc Dᵀ,bc,← Matrix.mul_assoc Dᵀ,d,← Matrix.mul_assoc B,
      ← Matrix.mul_assoc,bc,Matrix.mul_assoc Qᵀ,a,← Matrix.mul_assoc Qᵀ,t]
    simp only [Matrix.mul_assoc]
  have m : K*B=B*K := by
    rw [e,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc (B*D),bb,Matrix.mul_assoc Qᵀ,l,Matrix.mul_zero,← Matrix.mul_assoc B,
      ← Matrix.mul_assoc B,bb,← Matrix.mul_assoc B Qᵀ,r,Matrix.zero_mul]
  have i : B*K⁻¹=K⁻¹*B := by
    calc
      _ = K⁻¹*K*(B*K⁻¹) := by rw [nonsing_inv_mul _ u,Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc,← Matrix.mul_assoc K,m,Matrix.mul_assoc B,mul_nonsing_inv _ u,Matrix.mul_one]
  rw [transpose_mul,bt,Matrix.mul_assoc,Split.inverse_dual C K u k,← Matrix.mul_assoc,bc,Matrix.mul_assoc,i]

/-- Equality of axial traces at arbitrary rank. -/
theorem index (q : Q*Qᵀ=1) (b : B=1-Qᵀ*Q) (e : K=B*D*B+Qᵀ*Q) (u : IsUnit K.det)
    (c : IsUnit C.det) (a : Q*C=F*Q) (t : Qᵀ*F=C*Qᵀ) (d : Dᵀ*C=C*D)
    (s : Gᵀ*C=C*G) (r : Rᵀ*C=C*R) (j : R*G=G*R) (gw : G*D+D*G=2 • (D*G*R*D))
    (g : Q*G=H*Q) :
    let X := Qᵀ-K⁻¹*(B*D*Qᵀ)
    let L := Q*D*X
    trace (H*(1-Q*R*Qᵀ*L))=trace (G*(1-R*D)) := by
  intro X L
  obtain ⟨x,y,k⟩ := lift Q B D K q b e u
  change Q*X=1 at x
  change D*X=Qᵀ*L at y
  have v : 1-Q*R*Qᵀ*L = Q*((1-R*D)*X) := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,x,Matrix.mul_assoc R,y]
    simp only [Matrix.mul_assoc]
  have w : X*Q=1-K⁻¹*B*D := by rw [k,sub_sub_cancel]
  have z := Split.axial_dual C D G (K⁻¹*B) R c d (dual Q C D F B K q b e u a t d) s r j gw
  rw [v,← Matrix.mul_assoc,← g,Matrix.mul_assoc,← Matrix.mul_assoc G,trace_mul_comm,Matrix.mul_assoc,w,
    Matrix.mul_sub,Matrix.mul_one,trace_sub,← Matrix.mul_assoc,z,sub_zero]

end
end Paper.Compression
