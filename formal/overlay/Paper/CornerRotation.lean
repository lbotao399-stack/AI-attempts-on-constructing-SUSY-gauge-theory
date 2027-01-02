import Paper.BlockIndex

/-! # The axial rotation after elimination

The new contact is scalar on the supported rows of the average.
Hence the output generator is Hermitian in the original inner
product. Its Jacobian agrees with the fine one at every angle. -/

namespace Paper.Split
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} {b : ℕ} (cut : Lattice N) (U : GaugeField N)

private lemma supported (hb : 0<b) (hN : b ∣ N.val) :
    let Q := gluinoAverage b cut U
    Q*Qᵀ*Q = ((b:ℂ)^4)⁻¹ • Q := by
  intro Q
  ext p q
  rw [mul_apply,Matrix.smul_apply,Finset.sum_eq_single p]
  · have a : (Q*Qᵀ) p p =
        if (∀ i, offset b p.1 i=0) ∧ p=p then ((b:ℂ)^4)⁻¹ else 0 := by
      unfold Q
      rw [← Majorana.transpose,rows cut U hb hN]
    rw [a]
    by_cases h : ∀ i, offset b p.1 i=0
    · simp [h]
    · simp [h,Q,gluinoAverage]
  · intro j _ h
    unfold Q
    rw [← Majorana.transpose,rows cut U hb hN,if_neg fun e => h e.2.symm,zero_mul]
  · simp

private lemma commute (hb : 0<b) (hN : b ∣ N.val) (P : FieldOp N) :
    let Q := gluinoAverage b cut U
    let L := 1-Q*(P*Qᵀ)
    (1+Q*Qᵀ)*L=L*(1+Q*Qᵀ) := by
  intro Q L
  have a : Q*Qᵀ*Q=((b:ℂ)^4)⁻¹ • Q := supported cut U hb hN
  have t := congrArg Matrix.transpose a
  simp only [transpose_mul,transpose_transpose,transpose_smul] at t
  have m : Q*Qᵀ*(Q*(P*Qᵀ))=Q*(P*Qᵀ)*(Q*Qᵀ) := by
    rw [← mul_assoc,a,smul_mul_assoc,mul_assoc Q,mul_assoc P,t,mul_smul_comm,mul_smul_comm]
  unfold L
  rw [add_mul,one_mul,mul_add,mul_one,mul_sub,mul_one,sub_mul,one_mul,m]

lemma invariance {n : Type} [Fintype n] [DecidableEq n] (C G L R : Matrix n n ℂ)
    (t : Lᵀ*C=C*L) (g : Gᵀ*C=C*G) (d : Rᵀ*C=C*R)
    (q : R*G=G*R) (p : G*L+L*G=2 • (L*G*R*L)) (z : ℂ) :
    let V := NormedSpace.exp (z • (G*(1-R*L)))
    Vᵀ*(C*L)*V=C*L := by
  let H := G*(1-R*L)
  have m : (1-R*L)ᵀ*C=C*(1-L*R) := by
    rw [transpose_sub,transpose_one,transpose_mul,sub_mul,one_mul,mul_assoc,d,← mul_assoc,t,
      mul_assoc,mul_sub,mul_one]
  have a : Hᵀ*(C*L)=-(C*L*H) := by
    have r : (1-L*R)*G*L + L*(G*(1-R*L)) = G*L+L*G-2 • (L*G*R*L) := by
      rw [sub_mul,one_mul,mul_assoc L R,q]
      noncomm_ring
    rw [p,sub_self] at r
    unfold H
    rw [transpose_mul,← mul_assoc,mul_assoc _ Gᵀ,g,← mul_assoc,m,mul_assoc C,mul_assoc C,
      mul_assoc C,eq_neg_of_add_eq_zero_left r,mul_neg]
  letI : CStarAlgebra (Matrix n n ℂ) := {}
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have s : SemiconjBy (C*L) (z • H) (-(z • H)ᵀ) := by
    change _*_=_*_
    rw [transpose_smul,neg_mul,smul_mul_assoc,a,mul_smul_comm,smul_neg,neg_neg]
  have f := s.exp_neg_mul_mul_exp_eq_self
  rw [neg_neg,Matrix.exp_transpose] at f
  exact f

variable {S : Set (GaugeField N)} {c A r : ℝ}

/-- Every ordered word transforms by the fine anomaly. -/
theorem rotation (hb : 0<b) (hN : b ∣ N.val) (h : Regular U)
    (f : Controlled S (gluinoForm b cut) c A r) (m : U ∈ S) (α : ℝ) :
    let C := onSpin (N:=N) chargeConj
    let G := onSpin (N:=N) gammaFive
    let Q := gluinoAverage b cut U
    let L := 1-Q*((gluinoForm b cut U)⁻¹*Qᵀ)
    let R := 1+Q*Qᵀ
    let V := NormedSpace.exp ((I*α) • (G*(1-R*L)))
    Vᵀ*(C*L)*V = C*L ∧ V.det = Complex.exp (I*α*latticeIndex cut U) ∧
    ∀ O : Grass (Component N), berezin (gaussian (C*L) * subst V O) =
      Complex.exp (I*α*latticeIndex cut U) * berezin (gaussian (C*L) * O) := by
  intro C G Q L R V
  obtain ⟨t,u,p,a,_⟩ := identities b cut U h f m
  have g : Gᵀ*C=C*G := by unfold G C; rw [spin_transpose,five_transpose,five_comm]
  have w (B : Matrix (Fin 4) (Fin 4) ℂ) : R*onSpin B=onSpin B*R := by
    unfold R Q
    rw [add_mul,mul_add,one_mul,mul_one,mul_assoc,← Majorana.transpose_spin,← mul_assoc,
      ← Majorana.spin,mul_assoc]
  have d : Rᵀ*C=C*R := by
    have e : Rᵀ=R := by unfold R; rw [transpose_add,transpose_one,transpose_mul,transpose_transpose]
    rw [e]; exact w _
  have i : Vᵀ*(C*L)*V=C*L := invariance C G L R t g d (w _) p _
  have y : star R=R := by
    unfold R Q
    rw [← Majorana.transpose,star_add,star_one,star_mul,star_star]
  have z : R*L=L*R := commute cut U hb hN _
  have j : (G*(1-R*L)).IsHermitian := by
    have l : star L*G=G*L := u
    have s : star G=G := five_hermitian
    change star _ = _
    rw [star_mul,s,star_sub,star_one,star_mul,y,sub_mul,one_mul,mul_assoc,w,← mul_assoc,l,
      mul_assoc,z,mul_sub,mul_one]
  have v : V.det=Complex.exp (I*α*latticeIndex cut U) := by
    unfold V
    rw [exp_diagonalize _ j,← a]
  refine ⟨i,v,fun O => ?_⟩
  have e := berezin_subst V (gaussianOn (C*L)*O)
  rw [map_mul,gaussian_subst,i,v] at e
  exact e

end
end Paper.Split
