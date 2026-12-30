import Paper.Compression

/-! # The integral with an exact linear constraint

Adjoin one independent copy of the reference Gaussian on the output
space. A change of variables that exchanges the measured coordinate
with this copy has determinant one by the reference Pfaffian.
The output inserts the entire ordered word O, without added noise. -/

namespace Paper.Compression
open Matrix Split
noncomputable section
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable (Q : Matrix m n ℂ) (B D K C : Matrix n n ℂ) (F : Matrix m m ℂ)

omit [DecidableEq m] in
private lemma commute (b : B=1-Qᵀ*Q) (a : Q*C=F*Q) (t : Qᵀ*F=C*Qᵀ) :
    B*C=C*B := by
  rw [b,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,a,← Matrix.mul_assoc,t,Matrix.mul_assoc]

private lemma exchange (q : Q*Qᵀ=1) (b : B=1-Qᵀ*Q)
    (a : Q*C=F*Q) (t : Qᵀ*F=C*Qᵀ)
    (c : IsUnit C.det) (s : Cᵀ= -C) (f : IsUnit F.det) (r : Fᵀ= -F) :
    det (fromBlocks B Qᵀ Q 0)=1 := by
  obtain ⟨bt,bb,l,h,i⟩ := projection Q B q b
  have j := commute Q B C F b a t
  let M := fromBlocks C 0 0 F
  let T := fromBlocks B Qᵀ Q 0
  have m : IsUnit M.det := by unfold M; rw [det_fromBlocks_zero₂₁]; exact c.mul f
  have p : Mᵀ= -M := by unfold M; rw [fromBlocks_transpose,s,r,fromBlocks_neg]; simp
  have g : Tᵀ*M*T=M := by
    unfold T M
    rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
    simp only [bt,transpose_transpose,transpose_zero,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,
      j,t,a,Matrix.mul_assoc,bb,h,l,q,Matrix.mul_one]
    rw [← Matrix.mul_add,i,Matrix.mul_one]
  have e := berezin_subst T (gaussianOn M)
  rw [gaussian_subst,g] at e
  exact mul_right_cancel₀ (gaussian_both m p).2 (e.symm.trans (one_mul _).symm)

private lemma eliminate (q : Q*Qᵀ=1) (b : B=1-Qᵀ*Q) (e : K=B*D*B+Qᵀ*Q)
    (a : Q*C=F*Q) (t : Qᵀ*F=C*Qᵀ) (d : Dᵀ*C=C*D)
    (X : Matrix n m ℂ) (x : Q*X=1) (y : D*X=Qᵀ*(Q*D*X)) :
    (fromBlocks B X Q 0)ᵀ * fromBlocks (C*D) 0 0 F * fromBlocks B X Q 0 =
      fromBlocks (C*K) 0 0 (F*(Q*D*X)) := by
  obtain ⟨bt,_,_,h,_⟩ := projection Q B q b
  have j := commute Q B C F b a t
  have z : Xᵀ*(C*D)=(Q*D*X)ᵀ*(F*Q) := by
    rw [← d,← Matrix.mul_assoc,← transpose_mul,y,transpose_mul,transpose_transpose,Matrix.mul_assoc,a]
  have g : Xᵀ*Qᵀ=1 := by rw [← transpose_mul,x,transpose_one]
  have u : Xᵀ*(C*D)*X=F*(Q*D*X) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc C,y,← Matrix.mul_assoc C,← t,Matrix.mul_assoc Qᵀ F,← Matrix.mul_assoc Xᵀ,g,Matrix.one_mul]
  have l : B*(C*D)*X=0 := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc C,y,← Matrix.mul_assoc C,← t,Matrix.mul_assoc Qᵀ F,← Matrix.mul_assoc B,h,Matrix.zero_mul]
  have p : Xᵀ*(C*D)*B=0 := by
    rw [z,Matrix.mul_assoc,Matrix.mul_assoc F,(projection Q B q b).2.2.1,Matrix.mul_zero,Matrix.mul_zero]
  rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [bt,transpose_zero,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,u,l,p]
  rw [← Matrix.mul_assoc B,j,t,e,Matrix.mul_add]
  simp only [Matrix.mul_assoc]

/-- Exact projection of an ordered polynomial in the measured variable.
The same normalization applies at every field, including a vacuum zero. -/
theorem observable (q : Q*Qᵀ=1) (b : B=1-Qᵀ*Q) (e : K=B*D*B+Qᵀ*Q) (u : IsUnit K.det)
    (a : Q*C=F*Q) (t : Qᵀ*F=C*Qᵀ) (d : Dᵀ*C=C*D)
    (c : IsUnit C.det) (s : Cᵀ= -C) (f : IsUnit F.det) (r : Fᵀ= -F) (O : Grass m) :
    let X := Qᵀ-K⁻¹*(B*D*Qᵀ)
    let L := Q*D*X
    berezinOn (gaussianOn (C*D) * subst Q O) / berezinOn (gaussianOn C) =
      (berezinOn (gaussianOn (C*K)) / berezinOn (gaussianOn C)) *
      (berezinOn (gaussianOn (F*L) * O) / berezinOn (gaussianOn F)) := by
  intro X L
  obtain ⟨x,y,_⟩ := lift Q B D K q b e u
  change Q*X=1 at x
  have h : B*X=X-Qᵀ := by rw [b,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,x,Matrix.mul_one]
  have g : fromBlocks B X Q 0 = fromBlocks B Qᵀ Q 0 * fromBlocks 1 (X-Qᵀ) 0 1 := by
    rw [fromBlocks_multiply]
    simp [Matrix.mul_sub,h,x,q,(projection Q B q b).2.2.2.1]
  have j : det (fromBlocks B X Q 0)=1 := by rw [g,det_mul,exchange Q B C F q b a t c s f r]; simp
  have w : Q*(left (n:=n) (m:=m)*fromBlocks B X Q 0)=right (n:=n) (m:=m) := by
    unfold left right
    erw [fromCols_mul_fromBlocks]
    simp [mul_fromCols,(projection Q B q b).2.2.1,x]
  have z := berezin_change (eliminate Q B D K C F q b e a t d X x y) j (subst (left (m:=m)) (subst Q O))
  rw [subst_comp,subst_comp,w,blocks,blocks,mul_assoc,← map_mul] at z
  have cen : subst (right (n:=n)) (gaussianOn F) ∈ Central (n ⊕ m) := by
    change subst (right (n:=n)) (grassExp (form F)) ∈ Central (n ⊕ m)
    rw [exp_subst _ (form_body F),subst_form]
    exact exp_central (form_even _)
  have i := relative C F c s f r (gaussianOn (C*D)*subst Q O) (gaussianOn F)
  have k := relative C F c s f r (gaussianOn (C*K)) (gaussianOn (F*L)*O)
  rw [div_self (gaussian_both f r).2,mul_one,map_mul (subst (left (m:=m) (n:=n))),mul_assoc] at i
  rw [← i,← k, z,mul_assoc,Subalgebra.mem_center_iff.mp cen]

end
end Paper.Compression
