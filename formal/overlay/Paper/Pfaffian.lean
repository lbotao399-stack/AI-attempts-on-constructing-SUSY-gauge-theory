import Mathlib

/-! # Pfaffians

The Pfaffian is defined by the sum over permutations. We prove its behaviour under congruence and
compute it for `C * D` when `D` is normal and `Dᵀ C = C D`. -/
namespace Paper
open Matrix Equiv

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- `2^k k!` times the Pfaffian of `A`. The bijection `e` arranges the `2k` indices in ordered pairs;
only the overall sign depends on it. -/
def pfaffian (e : ι × Bool ≃ n) (A : Matrix n n ℂ) : ℂ :=
  ∑ s : Perm (ι × Bool), (Perm.sign s : ℤ) * ∏ i, A (e (s (i,false))) (e (s (i,true)))

lemma pfaffian_smul_pairs (A B : Matrix n n ℂ) (e : ι × Bool ≃ n) (s : Perm (ι × Bool)) :
    ∏ i, (Bᵀ*A*B) (e (s (i,false))) (e (s (i,true)))=
      ∑ f : ι × Bool → n, (∏ p, B (f p) (e (s p)))*∏ i, A (f (i,false)) (f (i,true)) := by
  have h : ∀ i, (Bᵀ*A*B) (e (s (i,false))) (e (s (i,true)))=
      ∑ g : Bool → n, (∏ b, B (g b) (e (s (i,b))))*A (g false) (g true) := by
    intro i
    rw [← (Equiv.boolArrowEquivProd n).symm.sum_comp,Fintype.sum_prod_type,Matrix.mul_apply,Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Matrix.transpose_apply]; ring
  simp_rw [h]
  rw [Finset.prod_univ_sum,Fintype.piFinset_univ,← (Equiv.curry ι Bool n).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib,Fintype.prod_prod_type]; rfl

/-- `Pf(Bᵀ A B) = det B · Pf A`. -/
theorem pfaffian_congr (e : ι × Bool ≃ n) (A B : Matrix n n ℂ) :
    pfaffian e (Bᵀ*A*B)=det B*pfaffian e A := by
  have key : ∀ f : ι × Bool → n, ∑ s : Perm (ι × Bool), ((Perm.sign s : ℤ):ℂ)*∏ p, B (f p) (e (s p))=
      det (of fun p q => B (f p) (e q)) := by
    intro f; rw [← Matrix.det_transpose,Matrix.det_apply']; rfl
  unfold pfaffian
  simp_rw [pfaffian_smul_pairs,Finset.mul_sum]
  rw [Finset.sum_comm]
  have step : ∀ f : ι × Bool → n, ∑ s : Perm (ι × Bool), ((Perm.sign s : ℤ):ℂ)*((∏ p, B (f p) (e (s p)))*
      ∏ i, A (f (i,false)) (f (i,true)))=det (of fun p q => B (f p) (e q))*∏ i, A (f (i,false)) (f (i,true)) := by
    intro f; rw [← key,Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [step]
  let F : Perm (ι × Bool) → (ι × Bool → n) := fun s p => e (s p)
  have inj : Function.Injective F := fun s t h => Equiv.ext fun p => e.injective (congrFun h p)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image F)),Finset.sum_image fun s _ t _ h => inj h]
  · refine Finset.sum_congr rfl fun s _ => ?_
    have d : det (of fun p q => B (F s p) (e q))=(Perm.sign s : ℤ)*det B := by
      have := Matrix.det_permute s (B.submatrix e e)
      rw [Matrix.det_submatrix_equiv_self] at this
      rw [← this]; rfl
    rw [d]; ring
  · intro f _ hf
    have : ¬Function.Injective f := by
      intro hi
      apply hf
      have hb : Function.Bijective (fun p => e.symm (f p)) :=
        Finite.injective_iff_bijective.mp (e.symm.injective.comp hi)
      exact Finset.mem_image.mpr ⟨Equiv.ofBijective _ hb,Finset.mem_univ _,by funext p; simp [F]⟩
    unfold Function.Injective at this; push Not at this
    obtain ⟨p,q,h,hn⟩ := this
    rw [Matrix.det_zero_of_row_eq hn (by funext r; simp [h]),zero_mul]

section Polynomials
variable {R : Type*} [CommSemiring R] [Algebra R ℂ]
lemma transpose_aeval (D : Matrix n n ℂ) (p : Polynomial R) :
    (Polynomial.aeval D p)ᵀ=Polynomial.aeval Dᵀ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial k a => simp [Polynomial.aeval_monomial,Matrix.transpose_mul,Matrix.transpose_pow,Algebra.algebraMap_eq_smul_one]
lemma intertwine_aeval {C D E : Matrix n n ℂ} (h : E*C=C*D) (p : Polynomial R) :
    Polynomial.aeval E p*C=C*Polynomial.aeval D p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq,add_mul,mul_add]
  | monomial k a =>
    have : E^k*C=C*D^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,mul_assoc,h,← mul_assoc,ih,mul_assoc,← pow_succ]
    simp [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,this]
end Polynomials
lemma conj_aeval (D : Matrix n n ℂ) (p : Polynomial ℝ) :
    (Polynomial.aeval D p).map star=Polynomial.aeval (D.map star) p := by
  have h : ∀ A : Matrix n n ℂ, A.map star=(starRingEnd ℂ).mapMatrix A := fun _ => rfl
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [h,map_add] at *; rw [hp,hq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,h,← map_pow]
    ext i j; simp

open scoped Matrix.Norms.L2Operator in
/-- A real function of a hermitian matrix is a real polynomial in it. -/
lemma cfc_is_polynomial (A : Matrix n n ℂ) (h : IsSelfAdjoint A) (f : ℝ → ℝ) :
    ∃ p : Polynomial ℝ, cfc f A=Polynomial.aeval A p := by
  classical
  let fin := A.finite_real_spectrum
  refine ⟨Lagrange.interpolate fin.toFinset id f,?_⟩
  rw [← cfc_polynomial _ A h]
  exact cfc_congr fun z hz => (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (fin.mem_toFinset.mpr hz)).symm

open scoped Matrix.Norms.L2Operator in
/-- A normal matrix has a square root that is a polynomial in it. -/
lemma exists_sqrt (D : Matrix n n ℂ) (h : IsStarNormal D) :
    ∃ p : Polynomial ℂ, Polynomial.aeval D p*Polynomial.aeval D p=D := by
  classical
  letI : CStarAlgebra (Matrix n n ℂ) := {}
  have fin : (spectrum ℂ D).Finite := Matrix.finite_spectrum D
  choose r hr using fun z : ℂ => IsAlgClosed.exists_pow_nat_eq z (n:=2) two_pos
  let p := Lagrange.interpolate fin.toFinset id r
  refine ⟨p,?_⟩
  rw [← map_mul,← cfc_polynomial (p*p) D]
  conv_rhs => rw [← cfc_id ℂ D]
  refine cfc_congr fun z hz => ?_
  have : p.eval z=r z := Lagrange.eval_interpolate_at_node r (Set.injOn_id _) (fin.mem_toFinset.mpr hz)
  simp only [Polynomial.eval_mul,this,id]
  rw [← sq]; exact hr z

/-- If `D` is normal and `Dᵀ C = C D`, then `Pf(C D)² = det D · Pf(C)²`. -/
theorem pfaffian_sq (e : ι × Bool ≃ n) (C D : Matrix n n ℂ) (hD : IsStarNormal D) (h : Dᵀ*C=C*D) :
    pfaffian e (C*D)^2=det D*pfaffian e C^2 := by
  obtain ⟨p,hp⟩ := exists_sqrt D hD
  have a : C*D=(Polynomial.aeval D p)ᵀ*C*Polynomial.aeval D p := by
    rw [transpose_aeval,intertwine_aeval h,mul_assoc,hp]
  have d : det D=det (Polynomial.aeval D p)^2 := by rw [sq,← det_mul,hp]
  rw [a,pfaffian_congr,d]; ring

/-- The standard symplectic matrix in the pairing `e`. -/
def pairing (e : ι × Bool ≃ n) : Matrix n n ℂ := of fun p q =>
  if (e.symm p).1=(e.symm q).1 then (if (e.symm p).2 = (e.symm q).2 then 0 else if (e.symm q).2 then 1 else -1) else 0
lemma pairing_apply (e : ι × Bool ≃ n) (x y : ι × Bool) : pairing e (e x) (e y)=
    if x.1=y.1 then (if x.2=y.2 then 0 else if y.2 then 1 else -1) else 0 := by simp [pairing]

lemma pair_term (e : ι × Bool ≃ n) (s : Perm (ι × Bool)) :
    ((Perm.sign s : ℤ):ℂ)*∏ i, pairing e (e (s (i,false))) (e (s (i,true)))=0 ∨
    ((Perm.sign s : ℤ):ℂ)*∏ i, pairing e (e (s (i,false))) (e (s (i,true)))=1 := by
  by_cases h : ∀ i, (s (i,false)).1=(s (i,true)).1
  · right
    have hs : ∀ i b, s (i,b)=((s (i,false)).1,(s (i,b)).2) := by
      intro i b; cases b
      · rfl
      · exact Prod.ext (h i).symm rfl
    have inj : Function.Injective fun i => (s (i,false)).1 := by
      intro i j hij
      have hij : (s (i,false)).1=(s (j,false)).1 := hij
      have ne : (s (i,false)).2≠(s (i,true)).2 := fun q => by
        have := s.injective (Prod.ext (h i) q); simp at this
      have : (s (j,false)).2=(s (i,false)).2 ∨ (s (j,false)).2=(s (i,true)).2 := by
        revert ne; generalize (s (i,false)).2=a; generalize (s (i,true)).2=b; generalize (s (j,false)).2=c
        revert a b c; decide
      rcases this with q | q
      · have := s.injective (a₁:=(j,false)) (a₂:=(i,false)) (Prod.ext hij.symm q)
        exact (congrArg Prod.fst this).symm
      · have := s.injective (a₁:=(j,false)) (a₂:=(i,true)) (Prod.ext (hij.symm.trans (h i)) q)
        exact (congrArg Prod.fst this).symm
    let π : Perm ι := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
    have flip : ∀ i, Function.Injective fun b => (s (i,b)).2 := by
      intro i a b hab
      have := s.injective (a₁:=(i,a)) (a₂:=(i,b)) (by rw [hs i a,hs i b]; exact Prod.ext rfl hab)
      exact congrArg Prod.snd this
    let φ : ι → Perm Bool := fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (flip i))
    have fac : s=(Equiv.prodCongrLeft fun _ : Bool => π)*(Equiv.prodCongrRight φ) := by
      ext1 ⟨i,b⟩
      rw [hs i b]; rfl
    have sg : (Perm.sign s : ℤ)=∏ i, (Perm.sign (φ i) : ℤ) := by
      rw [fac,Perm.sign_mul,Perm.sign_prodCongrLeft,Perm.sign_prodCongrRight]
      simp
    rw [sg]; push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [pairing_apply,if_pos (h i)]
    have v : ∀ b, (s (i,b)).2=φ i b := fun _ => rfl
    rw [v,v]
    generalize φ i=t
    revert t; intro t
    have : t=1 ∨ t=Equiv.swap false true := by revert t; decide
    rcases this with rfl | rfl <;> simp
  · left
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [pairing_apply,if_neg hi]),mul_zero]

theorem pfaffian_pairing (e : ι × Bool ≃ n) : pfaffian e (pairing e)≠0 := by
  have h : ∀ s : Perm (ι × Bool), ∃ k : ℕ,
      ((Perm.sign s : ℤ):ℂ)*∏ i, pairing e (e (s (i,false))) (e (s (i,true)))=k := fun s => by
    rcases pair_term e s with h | h
    · exact ⟨0,by rw [h]; simp⟩
    · exact ⟨1,by rw [h]; simp⟩
  choose k hk using h
  have one : k 1=1 := by
    have := hk 1
    simp only [Perm.sign_one,Perm.coe_one,id,pairing_apply] at this
    simp at this; exact_mod_cast this.symm
  unfold pfaffian
  simp_rw [hk]
  rw [← Nat.cast_sum]
  have : 0<∑ s, k s := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1,Finset.mem_univ _,by rw [one]; exact one_pos⟩
  exact_mod_cast this.ne'
end Paper
