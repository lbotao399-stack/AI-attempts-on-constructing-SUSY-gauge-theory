import Paper.Gauge

/-! # The lattice chiral rotation -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
/-- The generator `γ₅ (1 - D)` of the lattice chiral rotation. -/
noncomputable def chiralGenerator : FieldOp N := onSpin gammaFive * (1 - overlap cut U)
/-- The lattice index `ν = Tr γ₅ (1 - D)`. -/
noncomputable def latticeIndex : ℂ := trace (chiralGenerator cut U)
/-- The finite chiral rotation `exp(i α γ₅ (1 - D))`. -/
noncomputable def chiralRotation (α : ℝ) : FieldOp N := NormedSpace.exp ((I*α) • chiralGenerator cut U)

lemma exp_diagonalize {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (h : A.IsHermitian) (c : ℂ) :
    det (NormedSpace.exp (c • A))=Complex.exp (c*trace A) := by
  let V := h.eigenvectorUnitary
  have s : A=V.val*diagonal (fun i => (h.eigenvalues i:ℂ))*star V.val := h.spectral_theorem
  have v : IsUnit V.val := ⟨⟨V.val,star V.val,V.property.2,V.property.1⟩,rfl⟩
  have w : V.val⁻¹=star V.val := Matrix.inv_eq_left_inv V.property.1
  have e : c • A=V.val*diagonal (fun i => c*(h.eigenvalues i:ℂ))*V.val⁻¹ := by
    rw [w]; conv_lhs => rw [s]
    rw [← smul_mul_assoc,← mul_smul_comm]; congr 2; ext i j; by_cases k : i=j <;> simp [k]
  have t : trace A=∑ i, (h.eigenvalues i:ℂ) := h.trace_eq_sum_eigenvalues
  rw [e,Matrix.exp_conj _ _ v,Matrix.det_mul,Matrix.det_mul,Matrix.exp_diagonal,Matrix.det_diagonal,mul_right_comm,← Matrix.det_mul,
    w,V.property.2,Matrix.det_one,one_mul,t,Finset.mul_sum,Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.coe_exp]; exact (congrFun Complex.exp_eq_exp_ℂ _).symm

lemma generator_hermitian (h : Regular U) : (chiralGenerator cut U).IsHermitian := by
  have s := YM.CF.Lat.band adjointHom U cut (plaq_regular U h)
  have b : star _=_ := s.polar_star
  rw [polarity_is s,hermitian_is] at b
  have c : star (onSpin (N:=N) gammaFive)=onSpin gammaFive := by
    rw [← spin_is,YM.CF.Lat.spin_adj]; congr 1; exact YM.CF.gradingAdj
  have d : onSpin (N:=N) gammaFive*onSpin gammaFive=1 := by rw [spin_mul,five_sq,spin_one]
  have e : chiralGenerator cut U=(1/2:ℝ) • (onSpin gammaFive-cfc Real.sign (hermitianWilson cut U)) := by
    unfold chiralGenerator overlap
    rw [mul_sub,mul_one,mul_smul_comm,mul_add,mul_one,← mul_assoc,d,one_mul]; module
  rw [e]
  change star _=_
  rw [star_smul,star_sub,b,c,star_trivial]
/-- The chiral relation says that the generator is a symmetry of the bilinear form `C D`. -/
lemma generator_symmetry (h : Regular U) :
    (chiralGenerator cut U)ᵀ*(onSpin chargeConj*overlap cut U)=-(onSpin chargeConj*overlap cut U*chiralGenerator cut U) := by
  have g := (step02 cut U h).2.2.2.1
  have t := overlap_transpose cut U h
  have f : onSpin (N:=N) gammaFive*onSpin chargeConj=onSpin chargeConj*onSpin gammaFive := by rw [spin_mul,five_charge,spin_mul]
  unfold chiralGenerator
  rw [transpose_mul,transpose_sub,transpose_one,spin_transpose,five_transpose]
  have a : (1-(overlap cut U)ᵀ)*onSpin gammaFive*(onSpin chargeConj*overlap cut U)=
      onSpin chargeConj*((1-overlap cut U)*onSpin gammaFive*overlap cut U) := by
    calc _ = (1-(overlap cut U)ᵀ)*(onSpin gammaFive*onSpin chargeConj)*overlap cut U := by simp only [mul_assoc]
      _ = ((1-(overlap cut U)ᵀ)*onSpin chargeConj)*onSpin gammaFive*overlap cut U := by rw [f]; simp only [mul_assoc]
      _ = _ := by rw [sub_mul,t,one_mul,← mul_one_sub]; simp only [mul_assoc]
  rw [a,mul_assoc (onSpin chargeConj) (overlap cut U),← mul_neg]; congr 1
  have q : (1-overlap cut U)*onSpin gammaFive*overlap cut U+overlap cut U*(onSpin gammaFive*(1-overlap cut U))=
      onSpin gammaFive*overlap cut U+overlap cut U*onSpin gammaFive-2 • (overlap cut U*onSpin gammaFive*overlap cut U) := by
    noncomm_ring
  rw [g,sub_self] at q
  exact eq_neg_of_add_eq_zero_left q
/-- The massless action is invariant under the rotation. -/
theorem action_invariant (h : Regular U) (α : ℝ) :
    (chiralRotation cut U α)ᵀ*(onSpin chargeConj*overlap cut U)*chiralRotation cut U α=onSpin chargeConj*overlap cut U := by
  letI : CStarAlgebra (FieldOp N) := {}
  letI : NormedAlgebra ℚ (FieldOp N) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold chiralRotation
  rw [← Matrix.exp_transpose]
  have s : SemiconjBy (onSpin chargeConj*overlap cut U) ((I*α) • chiralGenerator cut U) (-((I*α) • chiralGenerator cut U)ᵀ) := by
    change _*_=_*_
    rw [transpose_smul,neg_mul,smul_mul_assoc,generator_symmetry cut U h,mul_smul_comm,smul_neg,neg_neg]
  have := s.exp_neg_mul_mul_exp_eq_self
  rwa [neg_neg] at this
/-- The exact chiral identity at every gauge field and source. The anomaly is the index. -/
theorem chiral_identity (h : Regular U) (α : ℝ) (J : FieldOp N) :
    gluinoIntegral cut U 0 ((chiralRotation cut U α)ᵀ*J*chiralRotation cut U α)=
      Complex.exp (I*α*latticeIndex cut U)*gluinoIntegral cut U 0 J := by
  have m : massive cut U 0=overlap cut U := by unfold massive; simp
  have e : onSpin chargeConj*overlap cut U+(chiralRotation cut U α)ᵀ*J*chiralRotation cut U α=
      (chiralRotation cut U α)ᵀ*(onSpin chargeConj*overlap cut U+J)*chiralRotation cut U α := by
    rw [mul_add,add_mul,action_invariant cut U h]
  have d : det (chiralRotation cut U α)=Complex.exp (I*α*latticeIndex cut U) := exp_diagonalize _ (generator_hermitian cut U h) _
  unfold gluinoIntegral
  rw [m,e,pfaffian_congr,d,mul_div_assoc]
end Paper
