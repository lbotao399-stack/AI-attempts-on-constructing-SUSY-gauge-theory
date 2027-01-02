import Paper.Target

/-! # Tests of the definitions in `Paper.Target`

Each theorem checks that a definition means what its docstring says. The names begin with `test_`. -/
namespace Paper
open Matrix Complex MeasureTheory Filter
open scoped Topology SchwartzMap InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-! ## Grassmann variables -/

/-- Generators anticommute. -/
theorem test_gluino_anticommute (p q : Component N) : gluino p * gluino q = -(gluino q * gluino p) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
/-- The Berezin integral of the product of all generators is one. -/
theorem test_berezin_top :
    berezin (List.ofFn fun i => gluino ((Fintype.equivFin (Component N)).symm i)).prod = 1 := by
  have h := ExteriorAlgebra.liftAlternating_apply_ιMulti (R:=ℂ)
    (fun k => if h : Fintype.card (Component N) = k then
      (Pi.basisFun ℂ (Component N)).det.domDomCongr ((Fintype.equivFin (Component N)).trans (finCongr h)) else 0)
    (fun i : Fin (Fintype.card (Component N)) => (Pi.single ((Fintype.equivFin (Component N)).symm i) 1 : Component N → ℂ))
  rw [ExteriorAlgebra.ιMulti_apply] at h
  refine h.trans ?_
  rw [dif_pos rfl]
  change (Pi.basisFun ℂ (Component N)).det (fun p => _) = 1
  convert (Pi.basisFun ℂ (Component N)).det_self using 2
  funext p; simp
/-- The Berezin integral of one vanishes, so an integral without the Gaussian weight is not normalizable. -/
theorem test_berezin_one : berezin (1 : Grassmann N) = 0 := by
  have h := ExteriorAlgebra.liftAlternating_one (R:=ℂ)
    (fun k => if h : Fintype.card (Component N) = k then
      (Pi.basisFun ℂ (Component N)).det.domDomCongr ((Fintype.equivFin (Component N)).trans (finCongr h)) else 0)
  refine h.trans ?_
  rw [dif_neg Fintype.card_ne_zero]; rfl

/-! ## Minkowski space -/

/-- The matrix with the given two-by-two blocks. -/
def blocks (a b c d : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := reindex finSumFinEquiv finSumFinEquiv (fromBlocks a b c d)
lemma blocks_mul (a b c d a' b' c' d' : Matrix (Fin 2) (Fin 2) ℂ) :
    blocks a b c d * blocks a' b' c' d' = blocks (a*a'+b*c') (a*b'+b*d') (c*a'+d*c') (c*b'+d*d') := by
  unfold blocks; rw [← fromBlocks_multiply]; exact (map_mul (reindexAlgEquiv ℂ ℂ finSumFinEquiv) _ _).symm
lemma blocks_eq (b c : Matrix (Fin 2) (Fin 2) ℂ) :
    blocks 0 b c 0 = !![0,0,b 0 0,b 0 1; 0,0,b 1 0,b 1 1; c 0 0,c 0 1,0,0; c 1 0,c 1 1,0,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma gamma_blocks (μ : Fin 4) : diracGamma μ = blocks 0 (sigma μ) (adjugate (sigma μ)) 0 := by
  fin_cases μ
  · change I • gamma 0 = blocks 0 !![0,1;1,0] (adjugate !![0,1;1,0]) 0
    rw [adjugate_fin_two_of,blocks_eq]; simp [gamma,smul_of]
  · change I • gamma 1 = blocks 0 !![0,-I;I,0] (adjugate !![0,-I;I,0]) 0
    rw [adjugate_fin_two_of,blocks_eq]; simp [gamma,smul_of]
  · change I • gamma 2 = blocks 0 !![1,0;0,-1] (adjugate !![1,0;0,-1]) 0
    rw [adjugate_fin_two_of,blocks_eq]; simp [gamma,smul_of]
  · change gamma 3 = blocks 0 1 (adjugate 1) 0
    rw [adjugate_one,blocks_eq]; simp [gamma]
lemma polar (A B : Matrix (Fin 2) (Fin 2) ℂ) : A * adjugate B + B * adjugate A = (trace A * trace B - trace (A*B)) • 1 ∧
    adjugate A * B + adjugate B * A = (trace A * trace B - trace (A*B)) • 1 := by
  rw [adjugate_fin_two,adjugate_fin_two]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [trace_fin_two,Matrix.vecMul,Matrix.mul_apply,dotProduct,Fin.sum_univ_two] <;> ring
lemma blocks_add (a b c d a' b' c' d' : Matrix (Fin 2) (Fin 2) ℂ) :
    blocks a b c d + blocks a' b' c' d' = blocks (a+a') (b+b') (c+c') (d+d') := by
  unfold blocks; rw [← fromBlocks_add]; rfl
lemma blocks_scalar (z : ℂ) : blocks (z•1) 0 0 (z•1) = z • 1 := by
  have h : fromBlocks (z•1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (z•1 : Matrix (Fin 2) (Fin 2) ℂ) = z • 1 := by
    rw [← fromBlocks_one,fromBlocks_smul]; simp
  unfold blocks; rw [h]; ext i j; simp [Matrix.one_apply]
/-- The gamma matrices satisfy the Clifford relations of the metric `(+,-,-,-)`. -/
theorem test_clifford (μ ν : Fin 4) : diracGamma μ * diracGamma ν + diracGamma ν * diracGamma μ =
    ((if μ = ν then 2 * metric μ else 0 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have t : trace (sigma μ) * trace (sigma ν) - trace (sigma μ * sigma ν) = (if μ = ν then 2 * metric μ else 0 : ℝ) := by
    fin_cases μ <;> fin_cases ν <;> simp [sigma,pauli,metric,trace_fin_two] <;> norm_num
  rw [gamma_blocks,gamma_blocks,blocks_mul,blocks_mul,blocks_add]
  simp only [zero_mul,mul_zero,add_zero,zero_add]
  rw [(polar _ _).1,(polar _ _).2,t,blocks_scalar]
/-- `x̂ = x₃ - x₀σ₀ - x₁σ₁ - x₂σ₂`. -/
def hat (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ∑ μ, ((metric μ * x μ : ℝ) : ℂ) • sigma μ
/-- The determinant of `x̂` is the Minkowski form. -/
theorem test_hat_det (x : Fin 4 → ℝ) : (hat x).det = lorentzForm x x := by
  simp [hat,lorentzForm,metric,sigma,pauli,Fin.sum_univ_four,Matrix.det_fin_two]
  ring_nf; simp; ring
/-- The matrices `sigma` are a basis of the two-by-two matrices. -/
lemma sigma_expand (Y : Matrix (Fin 2) (Fin 2) ℂ) : Y = ∑ μ, (trace (sigma μ * Y) / 2) • sigma μ := by
  have t0 : trace (sigma 0 * Y) = Y 1 0 + Y 0 1 := by simp [sigma,pauli,trace_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  have t1 : trace (sigma 1 * Y) = -(I * Y 1 0) + I * Y 0 1 := by simp [sigma,pauli,trace_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  have t2 : trace (sigma 2 * Y) = Y 0 0 - Y 1 1 := by simp [sigma,pauli,trace_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_two,sub_eq_add_neg]
  have t3 : trace (sigma 3 * Y) = Y 0 0 + Y 1 1 := by simp [sigma,trace_fin_two]
  have h := I_mul_I
  ext i j; rw [Fin.sum_univ_four,t0,t1,t2,t3]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp only [sigma,pauli,Fin.zero_eta,Fin.mk_one,cons_val,of_apply,cons_val_zero,cons_val_one,Matrix.one_apply_eq,Matrix.one_apply_ne,ne_eq,zero_ne_one,one_ne_zero,not_false_eq_true]
  · ring
  · linear_combination (Y 0 1 - Y 1 0)/2 * h
  · linear_combination (Y 1 0 - Y 0 1)/2 * h
  · ring
lemma sigma_adjoint (μ : Fin 4) : (sigma μ)ᴴ = sigma μ := by
  have h (i : Fin 3) : (pauli i)ᴴ = pauli i := by
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [pauli]
  fin_cases μ
  · exact h 0
  · exact h 1
  · exact h 2
  · exact Matrix.conjTranspose_one

/-- Only the time component survives the spin trace. -/
lemma sigma_diagonal (μ : Fin 4) :
    sigma μ 0 0 + sigma μ 1 1 = if μ = 3 then (2:ℂ) else 0 := by
  fin_cases μ
  · exact add_zero _
  · exact add_zero _
  · exact add_neg_cancel _
  · exact one_add_one_eq_two

lemma sigma_transform (A : SpecialLinearGroup (Fin 2) ℂ) (ν : Fin 4) :
    A.val * sigma ν * A.valᴴ = ∑ μ, ((metric μ * metric ν * lorentz A μ ν : ℝ) : ℂ) • sigma μ := by
  have m (μ : Fin 4) : metric μ * metric μ = 1 := by unfold metric; split_ifs <;> norm_num
  refine (sigma_expand _).trans (Finset.sum_congr rfl fun μ _ => congrArg (· • sigma μ) ?_)
  have r : star (trace (sigma μ * (A.val * sigma ν * A.valᴴ))) = trace (sigma μ * (A.val * sigma ν * A.valᴴ)) := by
    rw [← trace_conjTranspose]; simp only [conjTranspose_mul,conjTranspose_conjTranspose,sigma_adjoint]
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  have e : metric μ * metric ν * lorentz A μ ν = (trace (sigma μ * (A.val * sigma ν * A.valᴴ))).re / 2 := by
    simp only [lorentz,of_apply,← Matrix.mul_assoc]; linear_combination
      (metric ν * metric ν * (trace (sigma μ * A.val * sigma ν * A.valᴴ)).re / 2) * m μ +
      ((trace (sigma μ * A.val * sigma ν * A.valᴴ)).re / 2) * m ν
  rw [e]; push_cast; rw [conj_eq_iff_re.mp r]
/-- `lorentz` is the matrix of `x̂ ↦ A x̂ A*`. -/
theorem test_lorentz (A : SpecialLinearGroup (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    hat (lorentz A *ᵥ x) = A.val * hat x * A.valᴴ := by
  have m (μ : Fin 4) : ((metric μ:ℝ):ℂ) * metric μ = 1 := by unfold metric; split_ifs <;> norm_num
  simp only [hat,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,sigma_transform,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_smul]; congr 1
  simp only [mulVec,dotProduct]; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ => by linear_combination (-(metric μ:ℂ) * lorentz A μ ν * x ν) * m ν
/-- Lorentz transformations preserve the Minkowski form. -/
theorem test_lorentz_form (A : SpecialLinearGroup (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    lorentzForm (lorentz A *ᵥ x) (lorentz A *ᵥ x) = lorentzForm x x := by
  have h := congrArg Matrix.det (test_lorentz A x)
  rw [test_hat_det,det_mul,det_mul,det_conjTranspose,A.prop,test_hat_det] at h
  simp at h; exact_mod_cast h
lemma blocks_smul (z : ℂ) (a b c d : Matrix (Fin 2) (Fin 2) ℂ) : z • blocks a b c d = blocks (z•a) (z•b) (z•c) (z•d) := by
  unfold blocks; rw [← fromBlocks_smul]; rfl
/-- The gamma matrices are invariant when `spinor` acts on the spinor indices and `lorentz` on the vector index. -/
theorem test_spinor (A : SpecialLinearGroup (Fin 2) ℂ) (ν : Fin 4) :
    spinor A * diracGamma ν = (∑ μ, ((metric μ * metric ν * lorentz A μ ν : ℝ) : ℂ) • diracGamma μ) * spinor A := by
  have s : spinor A = blocks A.val 0 0 (A⁻¹).valᴴ := rfl
  have i₁ : A.valᴴ * (A⁻¹).valᴴ = 1 := by
    exact (conjTranspose_mul _ _).symm.trans ((congrArg conjTranspose (congrArg Subtype.val (inv_mul_cancel A))).trans conjTranspose_one)
  have i₂ : (A⁻¹).val * A.val = 1 := congrArg Subtype.val (inv_mul_cancel A)
  have a : adjugate (A.val * sigma ν * A.valᴴ) = (A⁻¹).valᴴ * adjugate (sigma ν) * (A⁻¹).val := by
    rw [adjugate_mul_distrib,adjugate_mul_distrib,← Matrix.mul_assoc]
    have c : (A⁻¹).val = adjugate A.val := Matrix.SpecialLinearGroup.coe_inv A
    rw [c]; exact congrArg (fun X => X * adjugate (sigma ν) * adjugate A.val) (adjugate_conjTranspose A.val).symm
  have l (c : Fin 4 → ℂ) : adjugate (∑ μ, c μ • sigma μ) = ∑ μ, c μ • adjugate (sigma μ) := by
    simp only [adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.sum_apply,Fin.sum_univ_four]
  have t := sigma_transform A ν
  have u := (congrArg adjugate t).symm.trans a
  rw [l] at u
  have q : (∑ μ, ((metric μ * metric ν * lorentz A μ ν : ℝ) : ℂ) • diracGamma μ) =
      blocks 0 (A.val * sigma ν * A.valᴴ) ((A⁻¹).valᴴ * adjugate (sigma ν) * (A⁻¹).val) 0 := by
    simp_rw [gamma_blocks]; rw [t,← u]
    simp only [Fin.sum_univ_four,blocks_smul,blocks_add,smul_zero,add_zero]
  rw [q,s,gamma_blocks,blocks_mul,blocks_mul]
  have j₁ : A.val * sigma ν * A.valᴴ * (A⁻¹).valᴴ = A.val * sigma ν := by rw [Matrix.mul_assoc,i₁,Matrix.mul_one]
  have j₂ : (A⁻¹).valᴴ * adjugate (sigma ν) * (A⁻¹).val * A.val = (A⁻¹).valᴴ * adjugate (sigma ν) := by
    rw [Matrix.mul_assoc,i₂,Matrix.mul_one]
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,j₁,j₂]
/-- Time-ordered Euclidean points lie in the tube. -/
theorem test_tube {k : ℕ} (y : Fin k → Space) (h : ∀ i j, i < j → y j 3 < y i 3) : euclidean y ∈ tube k := by
  intro i j hij
  have e (μ : Fin 4) : (euclidean y i μ - euclidean y j μ).im = if μ = 3 then y j 3 - y i 3 else 0 := by
    by_cases hμ : μ = 3 <;> simp [euclidean,hμ]; ring
  have := h i j hij
  constructor
  · rw [e,if_pos rfl]; linarith
  · simp_rw [e]; simp [lorentzForm,metric]; nlinarith

/-- The adjoint of the adjoint of a field is the field. -/
theorem test_conjugation (l n : Field) : ∑ m, star (conjugation l m) * conjugation m n = if l = n then 1 else 0 := by
  let M := (chargeConj * gamma 3)ᵀ
  have h (α β : Fin 4) : ∑ δ, star (M α δ) * M δ β = if α = β then 1 else 0 := by
    fin_cases α <;> fin_cases β <;> simp [M,chargeConj,gamma,Fin.sum_univ_four,Matrix.mul_apply]
  let e : Bool ⊕ (Fin 4 × Fin 4 × Fin 4) ≃ Field :=
    ⟨fun | .inl u => .bilinear u | .inr p => .strength p.1 p.2.1 p.2.2,fun | .bilinear u => .inl u | .strength a b c => .inr (a,b,c),
      fun x => by rcases x with _|_ <;> rfl,fun x => by cases x <;> rfl⟩
  rw [← e.sum_comp,Fintype.sum_sum_type]
  rcases l with u|⟨ρ,σ,α⟩ <;> rcases n with v|⟨ρ',σ',β⟩
  · cases u <;> cases v <;> simp [e,conjugation]
  · simp [e,conjugation]
  · simp [e,conjugation]
  · have k (a b δ) : star (conjugation (.strength ρ σ α) (.strength a b δ)) * conjugation (.strength a b δ) (.strength ρ' σ' β) =
        if ρ = a then if σ = b then (if ρ = ρ' ∧ σ = σ' then star (M α δ) * M δ β else 0) else 0 else 0 := by
      by_cases h₁ : ρ = a
      · by_cases h₂ : σ = b
        · subst h₁ h₂; by_cases h₃ : ρ = ρ' ∧ σ = σ' <;> simp [conjugation,M,-transpose_mul,h₃]
        · simp [conjugation,h₂]
      · simp [conjugation,h₁]
    simp only [e,Equiv.coe_fn_mk,Fintype.sum_prod_type,k,Field.strength.injEq]
    by_cases h₃ : ρ = ρ' ∧ σ = σ'
    · obtain ⟨rfl,rfl⟩ := h₃; simpa [conjugation] using h α β
    · have h₄ : ¬ (ρ = ρ' ∧ σ = σ' ∧ α = β) := fun h => h₃ ⟨h.1,h.2.1⟩
      simp [conjugation,h₃,h₄]

/-! ## Quantum theories -/
variable (T : QuantumTheory)

/-- The part of the supercurrent with coefficient `z` has no gamma trace, so it cannot stand alone in a theory with a scale. -/
theorem test_classical_trace (ρ σ : Fin 4) (h : ρ ≠ σ) :
    ∑ μ, (metric μ : ℂ) • (diracGamma μ * (diracGamma ρ * diracGamma σ * diracGamma μ)) = 0 := by
  have m (μ : Fin 4) : (metric μ : ℂ) * metric μ = 1 := by unfold metric; split_ifs <;> norm_num
  have c (a b : Fin 4) : diracGamma a * diracGamma b = (if a = b then 2 * metric a else 0 : ℂ) • 1 - diracGamma b * diracGamma a := by
    rw [eq_sub_iff_add_eq,test_clifford]; congr 1; split_ifs <;> push_cast <;> rfl
  have q (μ : Fin 4) : diracGamma μ * diracGamma μ = (metric μ : ℂ) • 1 := by
    have t := test_clifford μ μ
    rw [if_pos rfl,← two_smul ℂ] at t
    have u := congrArg (fun X => (1/2 : ℂ) • X) t
    simpa [smul_smul] using u
  have e (μ : Fin 4) : (metric μ : ℂ) • (diracGamma μ * (diracGamma ρ * diracGamma σ * diracGamma μ)) =
      (if σ = μ then 2 else 0 : ℂ) • (diracGamma μ * diracGamma ρ) - (if ρ = μ then 2 else 0 : ℂ) • (diracGamma μ * diracGamma σ) +
        diracGamma ρ * diracGamma σ := by
    rw [Matrix.mul_assoc (diracGamma ρ),c σ μ,Matrix.mul_sub,← Matrix.mul_assoc (diracGamma ρ),c ρ μ]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,q]
    simp only [Matrix.smul_mul,Matrix.one_mul,smul_sub,smul_smul,m,one_smul]
    by_cases a : σ = μ <;> by_cases b : ρ = μ <;> simp [a,b,mul_left_comm _ (2:ℂ),m]
    abel
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [c σ ρ,if_neg h.symm]; simp only [zero_smul,zero_sub,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  module
/-- A theory whose bilinears vanish is not interacting. -/
theorem test_zero_rejected (h : IsWightman T) (z : ∀ u f, T.field (.bilinear u) f = 0) : ¬ Interacting T := by
  intro i; obtain ⟨⟨f,g,e⟩,_⟩ := i ⟨T.vacuum,h.vacuum_mem⟩ rfl
  exact e (by simp [QuantumTheory.twoPoint,z])
/-- A scale invariant theory is not interacting in this sense. -/
theorem test_scaling_rejected (h : IsWightman T) (d : ℝ)
    (z : ∀ s > 0, ∀ f g f' g' : 𝓢(Space,ℂ), (∀ x, f' (s • x) = f x) → (∀ x, g' (s • x) = g x) →
      T.twoPoint ⟨T.vacuum,h.vacuum_mem⟩ f' g' = (s ^ d : ℝ) * T.twoPoint ⟨T.vacuum,h.vacuum_mem⟩ f g) : ¬ Interacting T := by
  intro i; obtain ⟨e,n,_⟩ := i ⟨T.vacuum,h.vacuum_mem⟩ rfl
  refine n ⟨d,T.twoPoint ⟨T.vacuum,h.vacuum_mem⟩,e,fun f g f' g' a b => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [z s hs f g _ _ (a s hs) (b s hs),← mul_assoc,← ofReal_mul,← Real.rpow_add hs]
  simp
/-- A theory in which the four-point functions of the fermionic fields are given by the two-point functions is not interacting. -/
theorem test_gaussian_rejected (h : IsWightman T)
    (z : ∀ (l : Fin 4 → Field) (f : Fin 4 → 𝓢(Space,ℂ)), (∀ j, (l j).fermionic) →
      let v := fun s : List (Fin 4) => ⟪T.vacuum, (T.word (s.map fun j => (l j,f j)) ⟨T.vacuum,h.vacuum_mem⟩ : T.H)⟫_ℂ
      v [0,1,2,3] = v [0,1] * v [2,3] - v [0,2] * v [1,3] + v [0,3] * v [1,2]) : ¬ Interacting T := by
  intro i; obtain ⟨_,_,l,f,a,b⟩ := i ⟨T.vacuum,h.vacuum_mem⟩ rfl
  exact b (z l f a)
/-- Supercharges make the energy nonnegative. -/
theorem test_energy (S : Supersymmetry T) (ψ : T.domain) :
    ∑ α, (‖S.Qstar α ψ‖^2 + ‖S.Q α ψ‖^2) = 4 * (⟪(ψ:T.H), T.momentum 3 ψ⟫_ℂ).re := by
  have h := congrArg Complex.re (congrArg₂ (·+·) (S.algebra 0 0 ψ ψ) (S.algebra 1 1 ψ ψ))
  rw [← mul_add, ← Finset.sum_add_distrib] at h
  simp only [← add_mul,sigma_diagonal,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
  rw [Fin.sum_univ_two]
  simp [← ofReal_pow] at h
  linarith
end
end Paper
