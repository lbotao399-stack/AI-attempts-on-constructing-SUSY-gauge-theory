import Paper.Grassmann
import Paper.Pfaffian

/-! # The actual top coefficient of the gluino Gaussian

Only the full degree contributes to Berezin integration. A permutation of the generator order
has one fixed sign. The factor 2^k k! occurs in the raw Pfaffian and cancels in its ratio.
The coefficient formula holds even when the matrix is singular. -/

namespace Paper.Berezin
open Matrix Equiv
noncomputable section

/-- Read the two slots of each factor from left to right, then move to the next factor. -/
def slots (k : ℕ) : Fin (k*2) ≃ Fin k × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

private lemma slots_apply {k : ℕ} (i : Fin k) (j : Fin 2) (h : i.val*2+j.val < k*2) :
    slots k ⟨i.val*2+j.val,h⟩ = (i,finTwoEquiv j) := by
  have eq : (⟨i.val*2+j.val,h⟩ : Fin (k*2)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*2+j.val = j.val+2*i.val
    omega
  rw [eq]
  simp [slots]

variable {n : Type} [Fintype n] [DecidableEq n] {k : ℕ}

/-- The product in a fixed order. Scalars commute with the generators but generators do not commute. -/
def word (f : Fin k × Bool → n) : Grass n :=
  (List.ofFn fun i : Fin k => gen (f (i,false)) * gen (f (i,true))).prod

omit [Fintype n] in
lemma word_as_wedge (f : Fin k × Bool → n) :
    word f = ExteriorAlgebra.ιMulti ℂ (k*2)
      (fun i => (Pi.single (f (slots k i)) 1 : n → ℂ)) := by
  rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, slots_apply]
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one]
  rfl

/-- Expand an ordered power. Only scalar matrix entries move past one another. -/
lemma power (M : Matrix n n ℂ) (k : ℕ) :
    (∑ p, ∑ q, M p q • (gen p * gen q)) ^ k =
      ∑ f : Fin k × Bool → n,
        (∏ i, M (f (i,false)) (f (i,true))) • word f := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    let e : (n × n) × (Fin k × Bool → n) ≃
        (Fin (k+1) × Bool → n) :=
      ((Equiv.prodCongr (Equiv.boolArrowEquivProd _).symm (Equiv.curry _ _ _)).trans
        (Fin.consEquiv fun _ => Bool → n)).trans (Equiv.curry _ _ _).symm
    have hz (p q : n) (f : Fin k × Bool → n) (b : Bool) :
        e ((p,q),f) (0,b) = (if b then q else p) := by
      cases b <;> rfl
    have hs (p q : n) (f : Fin k × Bool → n) (i : Fin k) (b : Bool) :
        e ((p,q),f) (i.succ,b) = f (i,b) := by
      simp [e,Fin.consEquiv]
    rw [pow_succ', ih]
    conv_rhs => rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Fin.prod_univ_succ, word, List.ofFn_succ, List.prod_cons, hz, hs,
      Bool.false_eq_true, if_false, if_true, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm _ (M p q)]

variable {r : ℕ}

/-- The order is the order of the insertion, including when nonadjacent slots coincide. -/
def insertion (g : Fin r → n) : Grass n := (List.ofFn fun i => gen (g i)).prod

/-- First all quadratic factors, then the inserted generators. -/
def order (k r : ℕ) : Fin (k*2+r) ≃ (Fin k × Bool) ⊕ Fin r :=
  finSumFinEquiv.symm.trans ((slots k).sumCongr (Equiv.refl _))

omit [Fintype n] in
lemma combined (f : Fin k × Bool → n) (g : Fin r → n) :
    word f * insertion g = ExteriorAlgebra.ιMulti ℂ (k*2+r)
      (fun i => (Pi.single (Sum.elim f g (order k r i)) 1 : n → ℂ)) := by
  rw [word_as_wedge, ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply,
      List.ofFn_add (n:=k*2) (m:=r), List.prod_append]
  have d (i : Fin (k*2)) : Fin.castLE (Nat.le_add_right (k*2) r) i = i.castAdd r := rfl
  simp only [order,d,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd,sumCongr_apply,Sum.map_inl,Sum.map_inr,Sum.elim_inl,
    Sum.elim_inr,refl_apply]
  rfl

/-- Top degree uses the orientation in the definition of the target integral. -/
lemma wedge_value {m : ℕ} (f : Fin m → n) :
    berezinOn (ExteriorAlgebra.ιMulti ℂ m (fun i => (Pi.single (f i) 1 : n → ℂ))) =
      if h : Fintype.card n = m then
        (Pi.basisFun ℂ n).det
          (fun p => (Pi.single (f (finCongr h ((Fintype.equivFin n) p))) 1 : n → ℂ))
      else 0 := by
  unfold berezinOn
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti]
  split <;> rfl

lemma deg_ne (M : Matrix n n ℂ) (g : Fin r → n) (h : Fintype.card n ≠ k*2+r) :
    berezinOn (((∑ p, ∑ q, M p q • (gen p * gen q)) ^ k) * insertion g) = 0 := by
  rw [power,Finset.sum_mul,map_sum]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [smul_mul_assoc,map_smul,combined,wedge_value,dif_neg h,smul_zero]

omit [Fintype n] in
lemma repeated (f : Fin k × Bool → n) (g : Fin r → n)
    (h : ¬ Function.Injective (Sum.elim f g)) : word f * insertion g = 0 := by
  rw [combined]
  apply AlternatingMap.map_eq_zero_of_not_injective
  intro hi
  apply h
  intro i j hij
  apply (order k r).symm.injective
  apply hi
  simp only [Equiv.apply_symm_apply,hij]

variable (e : ((Fin k × Bool) ⊕ Fin r) ≃ n)

omit [DecidableEq n] in
include e in
lemma count : Fintype.card n = k*2+r := by
  rw [← Fintype.card_congr e,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_fin]

/-- The sign of the ordered complementary list followed by the prescribed insertion. -/
def orientation : ℂ :=
  berezinOn (word (fun i => e (.inl i)) * insertion (fun j => e (.inr j)))

lemma orientation_sign :
    orientation e = ((Perm.sign (((Fintype.equivFin n).trans (finCongr (count e))).trans
      ((order k r).trans e)) : ℤ) : ℂ) := by
  let s : Perm n := ((Fintype.equivFin n).trans (finCongr (count e))).trans ((order k r).trans e)
  rw [orientation,combined,wedge_value,dif_pos (count e)]
  have combine : Sum.elim (fun i => e (.inl i)) (fun j => e (.inr j)) = e := by
    funext i
    cases i <;> rfl
  rw [combine]
  let b := Pi.basisFun ℂ n
  have d : (fun p => (Pi.single (e (order k r (finCongr (count e) ((Fintype.equivFin n) p)))) 1 : n → ℂ))
      = (fun i => b i) ∘ s := by
    funext p
    simp [s,b]
  rw [d, AlternatingMap.map_perm]
  change Perm.sign s • b.det (fun i => b i) = _
  rw [b.det_self,Units.smul_def,← Int.cast_smul_eq_zsmul ℂ,smul_eq_mul,mul_one]

lemma orientation_ne : orientation e ≠ 0 := by
  rw [orientation_sign]
  exact_mod_cast Units.ne_zero _

lemma permuted (s : Perm (Fin k × Bool)) :
    berezinOn (word (fun i => e (.inl (s i))) * insertion (fun j => e (.inr j))) =
      ((Perm.sign s : ℤ) : ℂ) * orientation e := by
  let u := s.sumCongr (1 : Perm (Fin r))
  let a := (order k r).symm.permCongr u
  let v : Fin (k*2+r) → n → ℂ := fun i => Pi.single (e (order k r i)) 1
  rw [orientation,combined,combined]
  have one : Sum.elim (fun i => e (.inl i)) (fun j => e (.inr j)) = e := by
    funext i
    cases i <;> rfl
  have two : Sum.elim (fun i => e (.inl (s i))) (fun j => e (.inr j)) = e ∘ u := by
    funext i
    cases i <;> rfl
  rw [one,two]
  have key : (fun i => (Pi.single ((e ∘ u) (order k r i)) 1 : n → ℂ)) = v ∘ a := by
    funext i
    simp [v,a]
  rw [key, AlternatingMap.map_perm]
  have sign : Perm.sign a = Perm.sign s := by
    simp [a,u,Perm.sign_permCongr,Perm.sign_sumCongr]
  rw [sign,Units.smul_def,← Int.cast_smul_eq_zsmul ℂ,map_smul]
  rfl

omit [Fintype n] [DecidableEq n] in
private lemma enumerates (f : Fin k × Bool → n)
    (h : Function.Injective (Sum.elim f (fun j => e (.inr j)))) :
    ∃ s : Perm (Fin k × Bool), (fun i => e (.inl (s i))) = f := by
  have left (i : Fin k × Bool) : ∃ t, e (.inl t) = f i := by
    obtain ⟨x,hx⟩ := e.surjective (f i)
    cases x with
    | inl t => exact ⟨t,hx⟩
    | inr j =>
      have nope : (Sum.inr j : (Fin k × Bool) ⊕ Fin r) = .inl i := h hx
      contradiction
  choose t ht using left
  have inj : Function.Injective t := by
    intro i j eq
    apply Sum.inl_injective (β:=Fin r)
    apply h
    change f i = f j
    rw [← ht,← ht j,eq]
  exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp inj),funext ht⟩

/-- The only nonvanishing summands use exactly the complement of the insertion. -/
lemma top_power (M : Matrix n n ℂ) :
    berezinOn (((∑ p, ∑ q, M p q • (gen p * gen q)) ^ k) *
      insertion (fun j => e (.inr j))) =
    orientation e * pfaffian (Equiv.refl (Fin k × Bool))
      (M.submatrix (fun i => e (.inl i)) (fun i => e (.inl i))) := by
  let F : Perm (Fin k × Bool) → (Fin k × Bool → n) := fun s i => e (.inl (s i))
  have inj : Function.Injective F := fun s t h =>
    Equiv.ext fun p => Sum.inl_injective (e.injective (congrFun h p))
  rw [power,Finset.sum_mul,map_sum,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image F)),
    Finset.sum_image fun s _ t _ h => inj h]
  · unfold pfaffian
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold F
    rw [smul_mul_assoc,map_smul,permuted,smul_eq_mul]
    simp only [Matrix.submatrix_apply,Equiv.refl_apply]
    ring
  · intro f _ hf
    have h : ¬Function.Injective (Sum.elim f (fun j => e (.inr j))) := by
      intro hi
      obtain ⟨s,hs⟩ := enumerates e f hi
      exact hf (Finset.mem_image.mpr ⟨s,Finset.mem_univ s,hs⟩)
    rw [smul_mul_assoc,repeated _ _ h,smul_zero,map_zero]

/-- The ordered insertion gives the signed complementary Pfaffian including the
factor converting the raw permutation sum to the ordinary Pfaffian. -/
theorem ordered_minor (M : Matrix n n ℂ) :
    berezinOn (gaussianOn M * insertion (fun j => e (.inr j))) =
    ((k.factorial:ℂ)⁻¹ * (1/2:ℂ)^k * orientation e) *
      pfaffian (Equiv.refl (Fin k × Bool))
        (M.submatrix (fun i => e (.inl i)) (fun i => e (.inl i))) := by
  have size := count e
  unfold gaussianOn form
  rw [Finset.sum_mul,map_sum,Finset.sum_eq_single k]
  · rw [smul_mul_assoc,map_smul,smul_pow,smul_mul_assoc,map_smul,top_power e,
      smul_eq_mul,smul_eq_mul]
    ring
  · intro i _ hi
    rw [smul_mul_assoc,map_smul,smul_pow,smul_mul_assoc,map_smul,
      deg_ne M _ (by omega),smul_zero,smul_zero]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

/-- A zero mode can be saturated. Nonvanishing is tested on the complement alone. -/
theorem minor_ne_iff (M : Matrix n n ℂ) :
    berezinOn (gaussianOn M * insertion (fun j => e (.inr j))) ≠ 0 ↔
    pfaffian (Equiv.refl (Fin k × Bool))
      (M.submatrix (fun i => e (.inl i)) (fun i => e (.inl i))) ≠ 0 := by
  have c : (k.factorial:ℂ)⁻¹ * (1/2:ℂ)^k * orientation e ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero (by exact_mod_cast (Nat.factorial_pos k).ne'))
      (pow_ne_zero _ (by norm_num))) (orientation_ne e)
  rw [ordered_minor, mul_ne_zero_iff, and_iff_right c]

/-- No product can reach the top degree if the unfilled degree is odd or negative. -/
theorem wrong_degree (M : Matrix n n ℂ) (g : Fin r → n)
    (h : ∀ j : ℕ, Fintype.card n ≠ j*2+r) :
    berezinOn (gaussianOn M * insertion g) = 0 := by
  unfold gaussianOn form
  rw [Finset.sum_mul,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_mul_assoc,map_smul,smul_pow,smul_mul_assoc,map_smul,deg_ne M _ (h j),
    smul_zero,smul_zero]

omit [Fintype n] in
theorem repeated_insertion (g : Fin r → n) (h : ¬Function.Injective g) : insertion g = 0 := by
  have k : ¬Function.Injective (Sum.elim (fun x : Fin 0 × Bool => Fin.elim0 x.1) g) := by
    intro hi
    exact h fun i j hij => Sum.inr_injective (hi (a₁:=Sum.inr i) (a₂:=Sum.inr j) hij)
  simpa [word] using repeated _ _ k

omit [Fintype n] [DecidableEq n] in
lemma relabel {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι × Bool ≃ n)
    (u : Fin k ≃ ι) (M : Matrix n n ℂ) :
    pfaffian ((u.prodCongr (Equiv.refl Bool)).trans e) M = pfaffian e M := by
  let t := u.prodCongr (Equiv.refl Bool)
  unfold pfaffian
  refine Fintype.sum_equiv t.permCongr _ _ fun s => ?_
  rw [Perm.sign_permCongr]
  congr 1
  refine Fintype.prod_equiv u _ _ fun i => ?_
  simp [t]

/-- With no insertion the complementary matrix is the whole matrix. -/
lemma gaussian_coefficient (f : Fin k × Bool ≃ n) (M : Matrix n n ℂ) :
    berezinOn (gaussianOn M) =
    ((k.factorial:ℂ)⁻¹ * (1/2:ℂ)^k * orientation ((Equiv.sumEmpty _ (Fin 0)).trans f)) *
      pfaffian f M := by
  have h := ordered_minor ((Equiv.sumEmpty _ (Fin 0)).trans f) M
  simpa only [insertion,List.ofFn_zero,List.prod_nil,mul_one,pfaffian,Matrix.submatrix_apply,
    Equiv.refl_apply,Equiv.trans_apply,Equiv.sumEmpty_apply_inl] using h

/-- The scalar is a single orientation sign divided by the expansion multiplicity.
It is nonzero and independent of the matrix. -/
theorem gaussian_pfaffian {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι × Bool ≃ n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ M : Matrix n n ℂ, berezinOn (gaussianOn M) = c * pfaffian e M := by
  let u := (Fintype.equivFin ι).symm
  let f := (u.prodCongr (Equiv.refl Bool)).trans e
  let k := Fintype.card ι
  refine ⟨(k.factorial:ℂ)⁻¹ * (1/2:ℂ)^k * orientation ((Equiv.sumEmpty _ (Fin 0)).trans f), ?_,
    fun M => (gaussian_coefficient f M).trans ?_⟩
  · exact mul_ne_zero (mul_ne_zero (inv_ne_zero (by exact_mod_cast (Nat.factorial_pos k).ne'))
      (pow_ne_zero _ (by norm_num))) (orientation_ne _)
  · rw [show pfaffian f M = _ from relabel e u M]

omit [DecidableEq n] in
/-- Every word with distinct labels and even complementary degree can be completed.
The prescribed order of the insertion is preserved. -/
theorem complete (g : Fin r → n) (hg : Function.Injective g)
    (size : Fintype.card n = k*2+r) :
    ∃ f : ((Fin k × Bool) ⊕ Fin r) ≃ n, (fun j => f (.inr j)) = g := by
  classical
  let b := Equiv.ofInjective g hg
  have size' : Fintype.card (Fin k × Bool) = Fintype.card {x : n // x ∉ Set.range g} := by
    rw [Fintype.card_subtype_compl (· ∈ Set.range g), ← Fintype.card_congr b,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, size]
    omega
  let u := Fintype.equivOfCardEq size'
  exact ⟨((u.sumCongr b).trans (Equiv.sumComm _ _)).trans (Equiv.sumCompl (· ∈ Set.range g)), rfl⟩

/-- For a word containing all generators the empty complementary Pfaffian is one.
The matrix can have any kernel. -/
theorem saturated (g : Fin r ≃ n) (M : Matrix n n ℂ) :
    berezinOn (gaussianOn M * insertion g) = orientation ((Equiv.emptySum (Fin 0 × Bool) _).trans g) := by
  let f := (Equiv.emptySum (Fin 0 × Bool) _).trans g
  change berezinOn (gaussianOn M * insertion (fun j => f (.inr j))) = orientation f
  rw [ordered_minor, pfaffian, Fintype.sum_subsingleton _ 1]
  simp

/-- Saturating all slots survives even at the zero matrix, where the vacuum integral
vanishes in every positive dimension. -/
theorem zero_mode (g : Fin (r+1) ≃ n) :
    berezinOn (gaussianOn (0 : Matrix n n ℂ)) = 0 ∧
    berezinOn (gaussianOn (0 : Matrix n n ℂ) * insertion g) ≠ 0 := by
  constructor
  · have h : Fintype.card n = r+1 := by rw [← Fintype.card_congr g,Fintype.card_fin]
    have h' := deg_ne (0 : Matrix n n ℂ) (fun i : Fin 0 => Fin.elim0 i) (k:=0) (by omega)
    simpa [gaussianOn,form,insertion,zero_pow_eq] using h'
  · rw [saturated]
    exact orientation_ne _

end
end Paper.Berezin
