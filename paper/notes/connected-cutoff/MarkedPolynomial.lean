import Paper.Average

/-! # Step 14. Exact extraction of ordered Grassmann insertions

For a skew pair source with entries +1 at (p,q) and -1 at (q,p),
one forward difference inserts θ_p θ_q, with no factor of two.
Iteration recovers all ordered even products. The Gaussian span is
exactly the even subspace. No inverse of the background form is used.
-/

namespace Paper.ConnectedCutoff
open Matrix
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The source orientation follows the order of the inserted generators. -/
def orientedPair (p q : n) : Matrix n n ℂ := single p q 1 - single q p 1

omit [Fintype n] in
theorem orientedPair_skew (p q : n) : (orientedPair p q)ᵀ = -orientedPair p q := by
  rw [orientedPair,transpose_sub,transpose_single,transpose_single,neg_sub]

private lemma single_form (p q : n) :
    form (single p q (1:ℂ)) = (1/2:ℂ) • (gen p * gen q) := by
  unfold form
  simp [Matrix.single_apply,ite_and,ite_smul]

theorem orientedPair_form (p q : n) : form (orientedPair p q) = gen p * gen q := by
  have h := form_add (orientedPair p q) (single q p 1)
  rw [show orientedPair p q + single q p 1 = single p q 1 from sub_add_cancel _ _,
    single_form,single_form,gen_swap q p,smul_neg,← sub_eq_add_neg] at h
  have k : form (orientedPair p q) = (1/2:ℂ) • (gen p * gen q) + (1/2:ℂ) • (gen p * gen q) := (sub_eq_iff_eq_add.mp h.symm)
  rw [k,← add_smul,show (1/2:ℂ)+(1/2:ℂ)=1 by norm_num,one_smul]

private lemma pair_exp (p q : n) : gaussianOn (orientedPair p q) = 1 + gen p * gen q := by
  have h := form_body (orientedPair p q)
  rw [orientedPair_form] at h
  have sq : (gen p * gen q) * (gen p * gen q) = 0 := by
    rw [mul_assoc,← mul_assoc (gen q),gen_swap q p,neg_mul,mul_neg,
      mul_assoc,gen_sq,mul_zero,mul_zero,neg_zero]
  change grassExp (form _) = _
  rw [orientedPair_form,← exp_extend h (K:=Fintype.card n+2) (by omega),
    Finset.sum_range_succ',Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun k _ => by rw [pow_succ,pow_succ,mul_assoc,sq,mul_zero,smul_zero]]
  simp [add_comm]

theorem gaussian_add (A B : Matrix n n ℂ) :
    gaussianOn (A+B) = gaussianOn A * gaussianOn B := by
  change grassExp (form _) = grassExp (form _) * grassExp (form _)
  rw [form_add,exp_add (form_even _) (form_even _) (form_body _) (form_body _)]

theorem gaussian_pair_difference (A : Matrix n n ℂ) (p q : n) :
    gaussianOn (A + orientedPair p q) - gaussianOn A = gaussianOn A * (gen p * gen q) := by
  rw [gaussian_add,pair_exp,mul_add,mul_one,add_sub_cancel_left]

theorem gaussian_pair_reversed (A : Matrix n n ℂ) (p q : n) :
    gaussianOn (A + orientedPair q p) - gaussianOn A =
      -(gaussianOn (A + orientedPair p q) - gaussianOn A) := by
  rw [gaussian_pair_difference,gaussian_pair_difference,gen_swap q p,mul_neg]

/-- The leading pair is read first, with no reordering of the tail. -/
def sourceDifference {E : Type*} [Sub E] (f : Matrix n n ℂ → E) :
    List (n × n) → Matrix n n ℂ → E
  | [], A => f A
  | (p,q)::l, A => sourceDifference f l (A + orientedPair p q) - sourceDifference f l A

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem gaussian_mixed_difference (L : Grass n →ₗ[ℂ] V) (l : List (n × n))
    (A : Matrix n n ℂ) :
    sourceDifference (fun M => L (gaussianOn M)) l A =
      L (gaussianOn A * word (l.flatMap fun p => [p.1,p.2])) := by
  induction l generalizing A with
  | nil => simp [sourceDifference,word]
  | cons p l ih =>
    rcases p with ⟨p,q⟩
    rw [sourceDifference,ih,ih,← map_sub,← sub_mul,gaussian_pair_difference,
      List.flatMap_cons,word_append]
    have e : word [p,q] = gen p * gen q := by simp [word]
    rw [e,mul_assoc]

/-- The linear span of the pure skew-source Gaussians. -/
def gaussianSpan (n : Type*) [Fintype n] [DecidableEq n] : Submodule ℂ (Grass n) :=
  Submodule.span ℂ {x | ∃ M : Matrix n n ℂ, Mᵀ = -M ∧ x = gaussianOn M}

private lemma gaussian_mem {M : Matrix n n ℂ} (h : Mᵀ = -M) :
    gaussianOn M ∈ gaussianSpan n := Submodule.subset_span ⟨M,h,rfl⟩

private lemma span_pair {x : Grass n} (hx : x ∈ gaussianSpan n) (p q : n) :
    x * gen p * gen q ∈ gaussianSpan n := by
  rw [mul_assoc]
  refine Submodule.span_induction (p:=fun z _ => z * (gen p * gen q) ∈ gaussianSpan n)
    ?_ (by simp) (fun a b _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
    (fun c z _ hz => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hz) hx
  rintro _ ⟨M,hM,rfl⟩
  rw [← gaussian_pair_difference]
  exact Submodule.sub_mem _ (gaussian_mem (by
    rw [transpose_add,hM,orientedPair_skew,neg_add])) (gaussian_mem hM)

private lemma negate_gen (p : n) :
    subst (-1 : Matrix n n ℂ) (gen p) = -gen p := by
  rw [subst_gen]
  simp [Matrix.one_apply]

private lemma span_parity (x : Grass n) :
    x + subst (-1 : Matrix n n ℂ) x ∈ gaussianSpan n ∧
    ∀ p, (x - subst (-1 : Matrix n n ℂ) x) * gen p ∈ gaussianSpan n := by
  induction x using grass_induction with
  | one =>
    have h1 : (1 : Grass n) ∈ gaussianSpan n := by
      have hz : gaussianOn (0 : Matrix n n ℂ) = 1 := by
        unfold gaussianOn
        rw [Finset.sum_range_succ']
        simp [form]
      exact hz ▸ gaussian_mem (M:=(0 : Matrix n n ℂ)) (by simp)
    rw [map_one]
    exact ⟨Submodule.add_mem _ h1 h1,fun p => by simp⟩
  | add x y hx hy =>
    rw [map_add,add_add_add_comm]
    refine ⟨Submodule.add_mem _ hx.1 hy.1,fun p => ?_⟩
    rw [show x + y - (subst (-1 : Matrix n n ℂ) x + subst (-1 : Matrix n n ℂ) y) =
      (x-subst (-1 : Matrix n n ℂ) x)+(y-subst (-1 : Matrix n n ℂ) y) by abel,add_mul]
    exact Submodule.add_mem _ (hx.2 p) (hy.2 p)
  | smul c x hx =>
    rw [map_smul,← smul_add,← smul_sub]
    exact ⟨Submodule.smul_mem _ c hx.1,fun p => by
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (hx.2 p)⟩
  | mul x p hx =>
    rw [map_mul,negate_gen,mul_neg,← sub_eq_add_neg,← sub_mul,sub_neg_eq_add,← add_mul]
    exact ⟨hx.2 p,fun q => span_pair hx.1 p q⟩

theorem gaussian_span_iff (x : Grass n) :
    x ∈ gaussianSpan n ↔ subst (-1 : Matrix n n ℂ) x = x := by
  constructor
  · intro hx
    refine Submodule.span_induction (p:=fun z _ => subst (-1 : Matrix n n ℂ) z = z)
      ?_ (map_zero _) (fun a b _ _ ha hb => by rw [map_add,ha,hb])
      (fun c z _ hz => by rw [map_smul,hz]) hx
    rintro _ ⟨M,_,rfl⟩
    rw [gaussian_subst]
    simp
  · intro h
    have k := Submodule.smul_mem (gaussianSpan n) (1/2 : ℂ) (span_parity x).1
    rw [h,← two_smul ℂ x,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul] at k
    exact k

theorem gaussian_even_reading (L R : Grass n →ₗ[ℂ] V)
    (h : ∀ A : Matrix n n ℂ, Aᵀ = -A → L (gaussianOn A) = R (gaussianOn A))
    (x : Grass n) (hx : subst (-1 : Matrix n n ℂ) x = x) : L x = R x := by
  refine Submodule.span_induction (p:=fun z _ => L z = R z)
    ?_ (by simp) (fun a b _ _ ha hb => by rw [map_add,map_add,ha,hb])
    (fun c z _ hz => by rw [map_smul,map_smul,hz]) ((gaussian_span_iff x).mpr hx)
  rintro _ ⟨M,hM,rfl⟩
  exact h M hM

theorem gaussian_even_word (L R : Grass n →ₗ[ℂ] V)
    (h : ∀ A : Matrix n n ℂ, Aᵀ = -A → L (gaussianOn A) = R (gaussianOn A))
    (l : List n) (hl : Even l.length) : L (word l) = R (word l) := by
  apply gaussian_even_reading L R h
  have hword (k : List n) : subst (-1 : Matrix n n ℂ) (word k) =
      (-1:ℂ)^k.length • word k := by
    induction k with
    | nil => simp [word]
    | cons p k ih =>
      rw [show word (p::k)=gen p * word k by simp [word],map_mul,negate_gen,ih,
        List.length_cons,pow_succ,mul_neg_one,neg_smul,neg_mul,mul_smul_comm]
  rw [hword,hl.neg_one_pow,one_smul]


/-- If the two readings are invariant under the fermion parity
substitution, testing only skew sources suffices on the full algebra. -/
theorem gaussian_reading_ext (L R : Grass n →ₗ[ℂ] V)
    (hL : ∀ x, L (subst (-1 : Matrix n n ℂ) x) = L x)
    (hR : ∀ x, R (subst (-1 : Matrix n n ℂ) x) = R x)
    (h : ∀ A : Matrix n n ℂ, Aᵀ = -A → L (gaussianOn A) = R (gaussianOn A)) :
    L = R := by
  apply LinearMap.ext
  intro x
  have e : subst (-1 : Matrix n n ℂ) (x + subst (-1 : Matrix n n ℂ) x) =
      x + subst (-1 : Matrix n n ℂ) x := by
    rw [map_add,subst_comp,neg_mul_neg,one_mul,subst_one,add_comm]
  have he := gaussian_even_reading L R h _ e
  rw [map_add,map_add,hL,hR,← two_smul ℂ,← two_smul ℂ] at he
  exact smul_right_injective V (by norm_num : (2:ℂ) ≠ 0) he

private theorem component_even (N : ℕ+) : Even (Fintype.card (Component N)) := by
  rw [← Fintype.card_congr (pairs N), Fintype.card_prod, Fintype.card_bool]
  exact ⟨_,mul_two _⟩

/-- The orientation in Paper.Target has even degree, including on odd
periods. This statement permits singular quadratic forms. -/
theorem marked_berezin_parity {N : ℕ+} (K : FieldOp N) (O : Grassmann N) :
    berezin (gaussian K * subst (-1 : FieldOp N) O) = berezin (gaussian K * O) := by
  have h := berezin_subst (-1 : FieldOp N) (gaussianOn K * O)
  rw [map_mul,gaussian_subst,transpose_neg,transpose_one,neg_mul,one_mul,
    neg_mul_neg,mul_one,det_neg,det_one,(component_even N).neg_one_pow,one_mul,one_mul] at h
  exact h

/-- Exact identification of all target marks from the skew-source
polynomial, using a common orientation and no inverse or vacuum division. -/
theorem marked_berezin_ext {N : ℕ+} (K : FieldOp N)
    (L : Grassmann N →ₗ[ℂ] ℂ)
    (hL : ∀ x, L (subst (-1 : FieldOp N) x) = L x)
    (h : ∀ J : FieldOp N, Jᵀ = -J → L (gaussian J) = berezin (gaussian (K+J)))
    (O : Grassmann N) :
    L O = berezin (gaussian K * O) := by
  let R := berezin (N:=N) ∘ₗ LinearMap.mulLeft ℂ (gaussian K)
  have he : L = R := by
    refine gaussian_reading_ext L R hL (marked_berezin_parity K) ?_
    intro J hJ
    change L (gaussian J) = berezin (gaussianOn K * gaussianOn J)
    rw [h J hJ,← gaussian_add]
    rfl
  exact LinearMap.congr_fun he O

/-- The literal ordered, mixed local-field product in latticeCorrelation.
No restriction is imposed on the positions, renormalization or labels. -/
theorem marked_lattice_word {N : ℕ+} (K : FieldOp N)
    (L : Grassmann N →ₗ[ℂ] ℂ)
    (hL : ∀ x, L (subst (-1 : FieldOp N) x) = L x)
    (h : ∀ J : FieldOp N, Jᵀ = -J → L (gaussian J) = berezin (gaussian (K+J)))
    (U : GaugeField (N*2)) {k : ℕ} (x : Fin k → Lattice N)
    (Z : Matrix Field Field ℂ) (l : Fin k → Field) :
    L (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod =
    berezin (gaussian K * (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod) :=
  marked_berezin_ext K L hL h _

end
end Paper.ConnectedCutoff
