import Paper.Grassmann
import Paper.Index
import Paper.Target

/-! # The gluino integral with a block kernel

A Gaussian kernel ties the field `σ` to the gluino `λ`. With this kernel the chiral rotation of `σ` acts at
each site separately, and the integral picks up only the lattice index. -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

/-- The matrix of `λᵀ C D λ - (σ-λ)ᵀ C (σ-λ)` in the pair `(σ,λ)`. -/
def kernel : Matrix (Component N ⊕ Component N) (Component N ⊕ Component N) ℂ :=
  fromBlocks (-onSpin chargeConj) (onSpin chargeConj) (onSpin chargeConj) (onSpin chargeConj * (overlap cut U - 1))
/-- The generator of the rotation `δσ = γ₅ σ`, `δλ = γ₅ (σ - D λ)`. -/
def pairGenerator : Matrix (Component N ⊕ Component N) (Component N ⊕ Component N) ℂ :=
  fromBlocks (onSpin gammaFive) 0 (onSpin gammaFive) (-(onSpin gammaFive * overlap cut U))
/-- The rotation `exp (iαγ₅)` at every site. -/
def siteRotation (α : ℝ) : FieldOp N := NormedSpace.exp ((I*α) • onSpin gammaFive)
/-- The rotation of the pair. -/
def pairRotation (α : ℝ) : Matrix (Component N ⊕ Component N) (Component N ⊕ Component N) ℂ :=
  NormedSpace.exp ((I*α) • pairGenerator cut U)

lemma five_comm : onSpin (N:=N) gammaFive*onSpin chargeConj=onSpin chargeConj*onSpin gammaFive := by
  rw [spin_mul,five_charge,spin_mul]
lemma charge_transpose : (onSpin (N:=N) chargeConj)ᵀ=-onSpin chargeConj := by rw [spin_transpose,charge_skew,spin_neg]
/-- `(C D)ᵀ = - C D`. -/
lemma charge_overlap (h : Regular U) : (onSpin chargeConj*overlap cut U)ᵀ=-(onSpin chargeConj*overlap cut U) := by
  rw [transpose_mul,charge_transpose,mul_neg,overlap_transpose cut U h]
lemma symmetry_algebra {n : Type*} [Fintype n] [DecidableEq n] (C G D : Matrix n n ℂ) (gt : Gᵀ=G) (c : G*C=C*G) (t : Dᵀ*C=C*D)
    (g : G*D+D*G=2 • (D*G*D)) :
    (fromBlocks G 0 G (-(G*D)))ᵀ*fromBlocks (-C) C C (C*(D-1))=-(fromBlocks (-C) C C (C*(D-1))*fromBlocks G 0 G (-(G*D))) := by
  have a : Dᵀ*G*C=C*D*G := by rw [mul_assoc,c,← mul_assoc,t]
  rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_neg]
  simp only [transpose_neg,transpose_mul,gt,transpose_zero,zero_mul,zero_add,mul_zero]
  congr 1
  · rw [mul_neg,c]; noncomm_ring
  · rw [mul_neg,neg_neg,← mul_assoc,c]; noncomm_ring
  · rw [neg_mul,a]; noncomm_ring
  · have e : Dᵀ*G*(C*(D-1))=C*(D*G*(D-1)) := by rw [← mul_assoc,a]; simp only [mul_assoc]
    have f : D*G*(D-1)+(D-1)*(G*D)=0 := by
      calc _ = 2 • (D*G*D)-(G*D+D*G) := by noncomm_ring
        _ = 0 := by rw [g,sub_self]
    rw [neg_mul,e,mul_neg,neg_neg,mul_assoc C,neg_eq_iff_add_eq_zero,← mul_add,f,mul_zero]
/-- The generator is a symmetry of the kernel. -/
lemma pair_symmetry (h : Regular U) : (pairGenerator cut U)ᵀ*kernel cut U=-(kernel cut U*pairGenerator cut U) :=
  symmetry_algebra _ _ _ (by rw [spin_transpose,five_transpose]) five_comm (overlap_transpose cut U h) (step02 cut U h).2.2.2.1
/-- The kernel is invariant under the rotation. -/
theorem kernel_invariant (h : Regular U) (α : ℝ) :
    (pairRotation cut U α)ᵀ*kernel cut U*pairRotation cut U α=kernel cut U := by
  letI : CStarAlgebra (Matrix (Component N ⊕ Component N) (Component N ⊕ Component N) ℂ) := {}
  letI : NormedAlgebra ℚ (Matrix (Component N ⊕ Component N) (Component N ⊕ Component N) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold pairRotation
  rw [← Matrix.exp_transpose]
  have s : SemiconjBy (kernel cut U) ((I*α) • pairGenerator cut U) (-((I*α) • pairGenerator cut U)ᵀ) := by
    change _*_=_*_
    rw [transpose_smul,neg_mul,smul_mul_assoc,pair_symmetry cut U h,mul_smul_comm,smul_neg,neg_neg]
  have := s.exp_neg_mul_mul_exp_eq_self
  rwa [neg_neg] at this

/-- The exponential of a lower block triangular matrix. -/
lemma exp_lower {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (a : Matrix n n ℂ) (b : Matrix m n ℂ) (d : Matrix m m ℂ) :
    ∃ x, NormedSpace.exp (fromBlocks a 0 b d)=fromBlocks (NormedSpace.exp a) 0 x (NormedSpace.exp d) := by
  letI : NormedAlgebra ℚ (Matrix (n ⊕ m) (n ⊕ m) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix m m ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  set A := fromBlocks a 0 b d with hA
  have p : ∀ k : ℕ, ∃ x, A^k=fromBlocks (a^k) 0 x (d^k) := by
    intro k
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih
      refine ⟨x*a+d^k*b,?_⟩
      rw [pow_succ,hx,hA,fromBlocks_multiply]; congr 1 <;> simp [pow_succ]
  have s : ∀ i j, HasSum (fun k : ℕ => ((k.factorial:ℂ)⁻¹ • A^k) i j) (NormedSpace.exp A i j) := fun i j =>
    Pi.hasSum.mp (Pi.hasSum.mp (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A) i) j
  have sa : ∀ i j, HasSum (fun k : ℕ => ((k.factorial:ℂ)⁻¹ • a^k) i j) (NormedSpace.exp a i j) := fun i j =>
    Pi.hasSum.mp (Pi.hasSum.mp (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) a) i) j
  have sd : ∀ i j, HasSum (fun k : ℕ => ((k.factorial:ℂ)⁻¹ • d^k) i j) (NormedSpace.exp d i j) := fun i j =>
    Pi.hasSum.mp (Pi.hasSum.mp (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) d) i) j
  refine ⟨(NormedSpace.exp A).toBlocks₂₁,?_⟩
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · refine (s _ _).unique ((sa i j).congr_fun fun k => ?_)
    obtain ⟨x,hx⟩ := p k; rw [hx]; rfl
  · refine (s _ _).unique ((hasSum_zero).congr_fun fun k => ?_)
    obtain ⟨x,hx⟩ := p k; rw [hx]; simp
  · rfl
  · refine (s _ _).unique ((sd i j).congr_fun fun k => ?_)
    obtain ⟨x,hx⟩ := p k; rw [hx]; rfl

lemma five_hermitian : (onSpin (N:=N) gammaFive).IsHermitian := by
  change star _=_; rw [← spin_is,YM.CF.Lat.spin_adj]; congr 1; exact YM.CF.gradingAdj
lemma five_trace : trace (onSpin (N:=N) gammaFive)=0 := by
  simp [trace,onSpin,gammaFive,Fintype.sum_prod_type,Fin.sum_univ_four]
lemma lower_eq : -(onSpin gammaFive*overlap cut U)=chiralGenerator cut U-onSpin gammaFive := by
  unfold chiralGenerator; noncomm_ring
/-- The rotation of the pair acts on `σ` as the rotation at each site; its determinant is `exp (iαν)`. -/
theorem pair_rotation (h : Regular U) (α : ℝ) : ∃ x y, pairRotation cut U α=fromBlocks (siteRotation α) 0 x y ∧
    det (pairRotation cut U α)=Complex.exp (I*α*latticeIndex cut U) := by
  unfold pairRotation pairGenerator siteRotation
  rw [fromBlocks_smul,smul_zero]
  obtain ⟨x,hx⟩ := exp_lower ((I*α:ℂ) • onSpin (N:=N) gammaFive) ((I*α:ℂ) • onSpin (N:=N) gammaFive) ((I*α:ℂ) • -(onSpin gammaFive*overlap cut U))
  refine ⟨x,_,hx,?_⟩
  have l : (-(onSpin gammaFive*overlap cut U)).IsHermitian := by
    rw [lower_eq]; exact (generator_hermitian cut U h).sub five_hermitian
  rw [hx,det_fromBlocks_zero₁₂,exp_diagonalize _ five_hermitian,exp_diagonalize _ l,five_trace,lower_eq,trace_sub,five_trace]
  simp [latticeIndex]

/-- The integral over `σ` and `λ` of an element that depends on `σ`, at one gauge field. -/
def fiber : Grassmann N →ₗ[ℂ] ℂ :=
  berezinOn ∘ₗ LinearMap.mulLeft ℂ (gaussianOn (kernel cut U)) ∘ₗ (subst first).toLinearMap
/-- The rotation of `σ` at each site multiplies the integral by `exp (iαν)`. -/
theorem fiber_rotation (h : Regular U) (α : ℝ) (A : Grassmann N) :
    fiber cut U (subst (siteRotation α) A)=Complex.exp (I*α*latticeIndex cut U)*fiber cut U A := by
  obtain ⟨x,y,e,d⟩ := pair_rotation cut U h α
  have k := gaussian_subst (pairRotation cut U α) (kernel cut U)
  rw [kernel_invariant cut U h] at k
  have q := first_mul (siteRotation α) x y
  rw [← e] at q
  have j := berezin_subst (pairRotation cut U α) (gaussianOn (kernel cut U)*subst first A)
  have r : subst (pairRotation cut U α) (subst first A)=subst first (subst (siteRotation α) A) :=
    (subst_comp _ _ _).trans ((congrArg (fun R => subst R A) q.symm).trans (subst_comp _ _ _).symm)
  rw [map_mul,k,r,d] at j
  exact j
end
end Paper
