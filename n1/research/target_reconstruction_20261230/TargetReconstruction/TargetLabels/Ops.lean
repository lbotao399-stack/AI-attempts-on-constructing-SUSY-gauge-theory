import Paper.TargetTests
import TargetReconstruction.Statements

/-!
# The operations on the labels of the target

The action of `SL(2,ℂ) × SL(2,ℂ)` on the labels of `Paper.Field` that extends `Paper.covariance`, and the adjoint with the coefficients
`Paper.conjugation`. The lemmas on `sigma` and `blocks` are those of `Paper.TargetTests`.
-/

namespace TargetReconstruction
open Matrix Complex Paper
open scoped ComplexConjugate
noncomputable section

lemma val_mul (A B : SL2) : (A*B).val = A.val * B.val := rfl
lemma val_one : (1 : SL2).val = 1 := rfl

/-! ## The vector part -/

/-- The complex Lorentz matrix of the pair `(A,B)`. -/
def lor (A B : SL2) : Matrix (Fin 4) (Fin 4) ℂ :=
  of fun μ ν => (metric μ : ℂ) * metric ν * (trace (sigma μ * A.val * sigma ν * B.valᵀ) / 2)

lemma metric_sq (μ : Fin 4) : (metric μ : ℂ) * metric μ = 1 := by unfold metric; split_ifs <;> norm_num

/-- `lor A B` is the matrix of `x ↦ A x Bᵀ` in the basis `metric μ • sigma μ`. -/
lemma sigma_pair (A B : SL2) (ν : Fin 4) :
    A.val * sigma ν * B.valᵀ = ∑ μ, ((metric μ : ℂ) * metric ν * lor A B μ ν) • sigma μ := by
  refine (sigma_expand _).trans (Finset.sum_congr rfl fun μ _ => congrArg (· • sigma μ) ?_)
  simp only [lor,of_apply,← Matrix.mul_assoc]
  generalize trace (sigma μ * A.val * sigma ν * B.valᵀ) = t
  linear_combination (-(metric ν : ℂ) * metric ν * t / 2) * metric_sq μ - (t / 2) * metric_sq ν

/-- `lor` is multiplicative. -/
lemma lor_mul (A B A' B' : SL2) : lor (A*A') (B*B') = lor A B * lor A' B' := by
  ext μ ν
  have e : sigma μ * (A*A').val * sigma ν * (B*B').valᵀ = sigma μ * A.val * (A'.val * sigma ν * B'.valᵀ) * B.valᵀ := by
    rw [val_mul,val_mul,transpose_mul]; simp only [Matrix.mul_assoc]
  simp only [lor,of_apply,Matrix.mul_apply]
  rw [e,sigma_pair A' B' ν]
  simp only [Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [lor,of_apply]
  generalize trace (sigma μ * A.val * sigma τ * B.valᵀ) = s
  generalize trace (sigma τ * A'.val * sigma ν * B'.valᵀ) = t
  linear_combination ((metric μ : ℂ) * metric τ * metric τ * metric ν * s * t / 4) * metric_sq ν

lemma lor_one : lor 1 1 = 1 := by
  ext μ ν
  simp only [lor,of_apply,val_one,transpose_one,Matrix.mul_one]
  fin_cases μ <;> fin_cases ν <;> simp [sigma,pauli,metric,trace_fin_two]

lemma IsConj.transpose {A B : SL2} (h : IsConj A B) : B.valᵀ = A.valᴴ := by rw [show B.val = _ from h]; rfl

/-- At `B = Ā` it is the Lorentz matrix of the target. -/
lemma lor_conj {A B : SL2} (h : IsConj A B) (μ ν : Fin 4) : lor A B μ ν = lorentz A μ ν := by
  have r : star (trace (sigma μ * A.val * sigma ν * A.valᴴ)) = trace (sigma μ * A.val * sigma ν * A.valᴴ) := by
    rw [← trace_conjTranspose]; simp only [conjTranspose_mul,conjTranspose_conjTranspose,sigma_adjoint]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [lor,lorentz,of_apply,h.transpose]
  push_cast; rw [conj_eq_iff_re.mp r]; ring

/-! ## The spinor part -/

/-- The matrix of the pair `(A,B)` on spinor indices: `A⁻¹` on the upper two, `Bᵀ` on the lower two. -/
def spin (A B : SL2) : Matrix (Fin 4) (Fin 4) ℂ := blocks (A⁻¹).val 0 0 B.valᵀ

/-- `spin` reverses products. -/
lemma spin_mul (A B A' B' : SL2) : spin (A*A') (B*B') = spin A' B' * spin A B := by
  unfold spin
  rw [blocks_mul,_root_.mul_inv_rev,val_mul,val_mul B B',transpose_mul]
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]

lemma spin_one : spin 1 1 = 1 := by
  unfold spin; rw [inv_one,val_one,transpose_one]
  simpa using blocks_scalar 1

/-- At `B = Ā` it is the matrix `spinor A⁻¹` of the target. -/
lemma spin_conj {A B : SL2} (h : IsConj A B) : spin A B = spinor A⁻¹ := by
  unfold spin; rw [h.transpose]
  change _ = blocks (A⁻¹).val 0 0 (A⁻¹⁻¹).valᴴ
  rw [inv_inv]

/-! ## The coefficients on the labels -/

/-- The labels as a sum of types. -/
def fieldSplit : Bool ⊕ (Fin 4 × Fin 4 × Fin 4) ≃ Field where
  toFun := Sum.elim .bilinear fun p => .strength p.1 p.2.1 p.2.2
  invFun
    | .bilinear u => .inl u
    | .strength ρ σ α => .inr (ρ,σ,α)
  left_inv x := by rcases x with _|_ <;> rfl
  right_inv x := by cases x <;> rfl

lemma field_sum {M : Type*} [AddCommMonoid M] (f : Field → M) :
    ∑ l, f l = ∑ u, f (.bilinear u) + ∑ ρ, ∑ σ, ∑ α, f (.strength ρ σ α) := by
  rw [← fieldSplit.sum_comp,Fintype.sum_sum_type]; simp only [Fintype.sum_prod_type]; rfl

/-- `Paper.covariance` for a pair `(A,B)`. -/
def coeff (A B : SL2) : Matrix Field Field ℂ
  | .bilinear u, .bilinear v => if u = v then 1 else 0
  | .strength ρ σ α, .strength ρ' σ' β => lor A B ρ' ρ * lor A B σ' σ * spin A B α β
  | _, _ => 0

lemma sum_three (f g h : Fin 4 → ℂ) : ∑ a, ∑ b, ∑ c, f a * g b * h c = (∑ a, f a) * (∑ b, g b) * ∑ c, h c := by
  simp only [← Finset.mul_sum,← Finset.sum_mul]

/-- `coeff` reverses products. So `v ↦ v ᵥ* coeff A B` is an action. -/
lemma coeff_mul (A B A' B' : SL2) : coeff (A*A') (B*B') = coeff A' B' * coeff A B := by
  ext l m
  rw [Matrix.mul_apply,field_sum]
  rcases l with u|⟨ρ,σ,α⟩ <;> rcases m with v|⟨ρ',σ',β⟩
  · simp [coeff]
  · simp [coeff]
  · simp [coeff]
  · simp only [coeff,zero_mul,Finset.sum_const_zero,zero_add]
    rw [lor_mul,spin_mul,Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,← sum_three]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma coeff_one : coeff 1 1 = 1 := by
  ext l m
  rcases l with u|⟨ρ,σ,α⟩ <;> rcases m with v|⟨ρ',σ',β⟩
  · simp [coeff,Matrix.one_apply]
  · simp [coeff]
  · simp [coeff]
  · simp only [coeff,lor_one,spin_one,Matrix.one_apply,Field.strength.injEq]
    by_cases a : ρ = ρ' <;> by_cases b : σ = σ' <;> by_cases c : α = β <;> simp [a,b,c,eq_comm]

/-- At `B = Ā` the coefficients are those of the target. -/
lemma coeff_conj {A B : SL2} (h : IsConj A B) (l m : Field) : coeff A B l m = covariance A l m := by
  rcases l with u|⟨ρ,σ,α⟩ <;> rcases m with v|⟨ρ',σ',β⟩
  · rfl
  · rfl
  · rfl
  · simp only [coeff,covariance,lor_conj h,spin_conj h]

/-! ## Polynomials in the matrix entries -/

/-- `F` is a polynomial in the entries of `A` and `B`. -/
def IsPoly (F : SL2 → SL2 → ℂ) : Prop := ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ, ∀ A B : SL2,
  F A B = p.eval fun i => if i.1 then A.val i.2.1 i.2.2 else B.val i.2.1 i.2.2

lemma isPoly_const (c : ℂ) : IsPoly fun _ _ => c := ⟨.C c,fun _ _ => by simp⟩
lemma isPoly_left (i j : Fin 2) : IsPoly fun A _ => A.val i j := ⟨.X (true,i,j),fun _ _ => by simp⟩
lemma isPoly_right (i j : Fin 2) : IsPoly fun _ B => B.val i j := ⟨.X (false,i,j),fun _ _ => by simp⟩
lemma IsPoly.add {F G : SL2 → SL2 → ℂ} : IsPoly F → IsPoly G → IsPoly fun A B => F A B + G A B
  | ⟨p,hp⟩, ⟨q,hq⟩ => ⟨p+q,fun A B => by simp only [hp,hq,map_add]⟩
lemma IsPoly.mul {F G : SL2 → SL2 → ℂ} : IsPoly F → IsPoly G → IsPoly fun A B => F A B * G A B
  | ⟨p,hp⟩, ⟨q,hq⟩ => ⟨p*q,fun A B => by simp only [hp,hq,map_mul]⟩
lemma isPoly_sum {ι : Type*} (s : Finset ι) {F : ι → SL2 → SL2 → ℂ} (h : ∀ i, IsPoly (F i)) : IsPoly fun A B => ∑ i ∈ s, F i A B := by
  choose p hp using h
  exact ⟨∑ i ∈ s, p i,fun A B => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hp i A B⟩

lemma isPoly_matrix_mul {l m n : Type*} [Fintype m] {M : SL2 → SL2 → Matrix l m ℂ} {N : SL2 → SL2 → Matrix m n ℂ}
    (hM : ∀ i j, IsPoly fun A B => M A B i j) (hN : ∀ i j, IsPoly fun A B => N A B i j) (i : l) (j : n) :
    IsPoly fun A B => (M A B * N A B) i j := by
  simp only [Matrix.mul_apply]; exact isPoly_sum _ fun k => (hM i k).mul (hN k j)

lemma isPoly_inv (i j : Fin 2) : IsPoly fun A _ => (A⁻¹).val i j := by
  have e (A : SL2) : (A⁻¹).val = !![A.val 1 1,-A.val 0 1;-A.val 1 0,A.val 0 0] :=
    (Matrix.SpecialLinearGroup.coe_inv A).trans (adjugate_fin_two _)
  have n (i j : Fin 2) : IsPoly fun A _ => -A.val i j := by simpa using (isPoly_const (-1)).mul (isPoly_left i j)
  simp only [e]
  fin_cases i <;> fin_cases j
  · exact isPoly_left 1 1
  · exact n 0 1
  · exact n 1 0
  · exact isPoly_left 0 0

lemma isPoly_lor (μ ν : Fin 4) : IsPoly fun A B => lor A B μ ν := by
  have h (i j : Fin 2) : IsPoly fun A B => (sigma μ * A.val * sigma ν * B.valᵀ) i j :=
    isPoly_matrix_mul (M := fun A _ => sigma μ * A.val * sigma ν) (N := fun _ B => B.valᵀ)
      (isPoly_matrix_mul (M := fun A _ => sigma μ * A.val) (N := fun _ _ => sigma ν)
        (isPoly_matrix_mul (M := fun _ _ => sigma μ) (N := fun A _ => A.val) (fun _ _ => isPoly_const _) isPoly_left)
        fun _ _ => isPoly_const _)
      (fun i j => isPoly_right j i) i j
  have e (A B : SL2) : lor A B μ ν = ((metric μ : ℂ) * metric ν / 2) * ∑ i, (sigma μ * A.val * sigma ν * B.valᵀ) i i := by
    simp only [lor,of_apply,trace,diag_apply]; ring
  simp only [e]
  exact (isPoly_const _).mul (isPoly_sum _ fun i => h i i)

lemma isPoly_spin (α β : Fin 4) : IsPoly fun A B => spin A B α β := by
  simp only [spin,blocks,reindex_apply,submatrix_apply]
  generalize (finSumFinEquiv (m:=2) (n:=2)).symm α = a
  generalize (finSumFinEquiv (m:=2) (n:=2)).symm β = b
  rcases a with a|a <;> rcases b with b|b
  · exact isPoly_inv a b
  · exact isPoly_const 0
  · exact isPoly_const 0
  · exact isPoly_right b a

lemma isPoly_coeff (l m : Field) : IsPoly fun A B => coeff A B l m := by
  rcases l with u|⟨ρ,σ,α⟩ <;> rcases m with v|⟨ρ',σ',β⟩
  · exact isPoly_const _
  · exact isPoly_const 0
  · exact isPoly_const 0
  · exact ((isPoly_lor _ _).mul (isPoly_lor _ _)).mul (isPoly_spin _ _)

/-! ## The operations -/

/-- A linear map on labels is determined by the unit vectors. -/
lemma label_sum {M : Type*} [AddCommMonoid M] [Module ℂ M] (r : (Field → ℂ) →ₗ[ℂ] M) (v : Field → ℂ) :
    r v = ∑ m, v m • r (Pi.single m 1) := by
  refine (LinearMap.pi_apply_eq_sum_univ r v).trans (Finset.sum_congr rfl fun m _ => ?_)
  congr 2; ext j; simp [Pi.single_apply,eq_comm]

/-- The operations on the labels of the target. -/
def targetOps : Ops (Field → ℂ) where
  star :=
    { toFun := fun v m => ∑ l, conj (v l) * conjugation l m
      map_add' := fun v w => by ext m; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := fun z v => by ext m; simp [Finset.mul_sum,mul_assoc] }
  rot :=
    { toFun := fun g => (coeff g.1 g.2).vecMulLinear
      map_one' := LinearMap.ext fun v => (congrArg (v ᵥ* ·) coeff_one).trans (vecMul_one v)
      map_mul' := fun g h => LinearMap.ext fun v =>
        (congrArg (v ᵥ* ·) (coeff_mul g.1 g.2 h.1 h.2)).trans (vecMul_vecMul v _ _).symm }
  finite v := ⟨⊤,inferInstance,trivial,fun _ _ _ => trivial⟩
  polynomial v r := by
    have h : IsPoly fun A B => ∑ m, (∑ l, v l * coeff A B l m) * r (Pi.single m 1) :=
      isPoly_sum _ fun m => (isPoly_sum _ fun l => (isPoly_const (v l)).mul (isPoly_coeff l m)).mul (isPoly_const _)
    obtain ⟨p,hp⟩ := h
    exact ⟨p,fun A B => (label_sum r _).trans (hp A B)⟩

/-- `targetOps` has the coefficients of the target. -/
theorem forTarget : ForTarget targetOps where
  rot A B h l := by
    ext m
    change (Pi.single l 1 ᵥ* coeff A B) m = _
    rw [single_one_vecMul]; exact coeff_conj h l m
  star l := by
    ext m
    change ∑ k, conj ((Pi.single l 1 : Field → ℂ) k) * conjugation k m = _
    rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk]) (by simp)]; simp

/-- The operations of the target exist. -/
theorem targetOps_exist : TargetOps := ⟨targetOps,forTarget⟩

end
end TargetReconstruction
