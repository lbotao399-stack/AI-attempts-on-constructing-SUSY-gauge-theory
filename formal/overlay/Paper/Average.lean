import Paper.Theory
import Paper.Charge

/-! # The Gaussian average of the gluino in terms of the original integral

`fiber` integrates over the gluino `λ` and over `σ = λ + ξ`, where `ξ` is Gaussian and independent at each site. Hence
the integral of an element of `σ` is the original integral of its average over `ξ`. -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Module
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma form_even (M : Matrix n n ℂ) : form M ∈ Central n := by
  refine central_of_even ?_
  rw [subst_form]; simp
lemma form_body (M : Matrix n n ℂ) : body (form M)=0 := by
  unfold form; simp [body_gen]
lemma form_add (M K : Matrix n n ℂ) : form (M+K)=form M+form K := by
  unfold form; rw [← smul_add]; simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
lemma exp_add {x y : Grass n} (hx : x ∈ Central n) (hy : y ∈ Central n) (bx : body x=0) (b : body y=0) :
    grassExp (x+y)=grassExp x*grassExp y := by
  letI := rational (n:=n)
  let s : Central n := ⟨x,hx⟩; let t : Central n := ⟨y,hy⟩
  have e := IsNilpotent.exp_add_of_commute (Commute.all s t) ⟨_,central_power (x:=s) bx⟩ ⟨_,central_power (x:=t) b⟩
  have k := congrArg Subtype.val e
  have c : body (s+t).val=0 := by change body (x+y)=0; rw [map_add,bx,b,add_zero]
  exact (central_exp c).symm.trans (k.trans (congrArg₂ (·*·) (central_exp (x:=s) bx) (central_exp (x:=t) b)))
lemma exp_central {x : Grass n} (hx : x ∈ Central n) : grassExp x ∈ Central n :=
  Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hx k) _
lemma exp_extend {x : Grass n} (b : body x=0) {K : ℕ} (h : Fintype.card n+1 ≤ K) :
    ∑ k ∈ Finset.range K, (k.factorial:ℂ)⁻¹ • x^k=grassExp x := by
  refine (Finset.sum_subset (Finset.range_mono h) fun k _ hk => ?_).symm
  rw [pow_eq_zero_of_le (by simpa using hk) (power_zero b),smul_zero]
/-- Substitutions commute with exponentials, also when the number of generators changes. -/
lemma exp_subst {m : Type*} [Fintype m] [DecidableEq m] (R : Matrix n m ℂ) {x : Grass n} (b : body x=0) :
    subst R (grassExp x)=grassExp (subst R x) := by
  rw [← exp_extend b (le_max_left _ (Fintype.card m+1)),← exp_extend (by rw [body_subst,b]) (le_max_right (Fintype.card n+1) _),map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul,map_pow]
/-- The second half of a doubled set of generators. -/
def second : Matrix n (n ⊕ n) ℂ := fromCols 0 1
lemma gaussian_blocks (A B : Matrix n n ℂ) : gaussianOn (fromBlocks A 0 0 B)=subst first (gaussianOn A)*subst second (gaussianOn B) := by
  have a : (first (n:=n))ᵀ*A*(first (n:=n))=fromBlocks A 0 0 (0 : Matrix n n ℂ) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [first,Matrix.mul_apply,fromCols,Matrix.one_apply]
  have b : (second (n:=n))ᵀ*B*(second (n:=n))=fromBlocks (0 : Matrix n n ℂ) 0 0 B := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [second,Matrix.mul_apply,fromCols,Matrix.one_apply]
  have s : fromBlocks A 0 0 B=fromBlocks A 0 0 (0 : Matrix n n ℂ)+fromBlocks (0 : Matrix n n ℂ) 0 0 B := by
    rw [fromBlocks_add]; simp
  change grassExp (form _)=subst first (grassExp (form A))*subst second (grassExp (form B))
  rw [exp_subst _ (form_body A),exp_subst _ (form_body B),subst_form,subst_form,a,b,s,form_add,
    exp_add (form_even _) (form_even _) (form_body _) (form_body _)]

/-- The functional `x ↦ ∫ x(λ) y(ξ,λ)`. -/
def slice (y : Grass (n ⊕ n)) : Grass n →ₗ[ℂ] ℂ := berezinOn ∘ₗ LinearMap.mulRight ℂ y ∘ₗ (subst (second (n:=n))).toLinearMap
/-- The partial integral over the first half of the generators: `∫ x(λ) y(ξ,λ) = ∫ P(y)(λ) x(λ)`. -/
def partialIntegral : Grass (n ⊕ n) →ₗ[ℂ] Grass n where
  toFun y := weightOf (slice y)
  map_add' x y := by
    unfold weightOf; rw [← map_add]; congr 1; ext a; simp [slice,mul_add]
  map_smul' c x := by
    unfold weightOf; rw [← map_smul]; congr 1; ext a; simp [slice]
lemma partial_spec (y : Grass (n ⊕ n)) (x : Grass n) : berezinOn (subst second x*y)=berezinOn (partialIntegral y*x) :=
  weightOf_spec (slice y) x

/-! ## Scaling -/
lemma scale_expand (x : Grass n) : ∃ (m : ℕ) (c : ℕ → Grass n), ∀ t : ℂ, subst (t • (1 : Matrix n n ℂ)) x=∑ i ∈ Finset.range m, t^i • c i := by
  have g : ∀ (t : ℂ) (p : n), subst (t • (1 : Matrix n n ℂ)) (gen p)=t • gen p := fun t p => by
    rw [subst_gen]; simp [Matrix.one_apply]
  induction x using grass_induction with
  | one => exact ⟨1,fun _ => 1,fun t => by simp⟩
  | add x y hx hy =>
    obtain ⟨m,c,h⟩ := hx; obtain ⟨k,d,e⟩ := hy
    refine ⟨max m k,fun i => (if i < m then c i else 0)+if i < k then d i else 0,fun t => ?_⟩
    rw [map_add,h,e]
    simp only [smul_add,Finset.sum_add_distrib,smul_ite,smul_zero]
    rw [← Finset.sum_filter,← Finset.sum_filter]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp only [Finset.mem_range,Finset.mem_filter]; omega
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp only [Finset.mem_range,Finset.mem_filter]; omega
  | smul a x hx =>
    obtain ⟨m,c,h⟩ := hx
    refine ⟨m,fun i => a • c i,fun t => ?_⟩
    rw [map_smul,h,Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  | mul x p hx =>
    obtain ⟨m,c,h⟩ := hx
    refine ⟨m+1,fun i => if i = 0 then 0 else c (i-1)*gen p,fun t => ?_⟩
    rw [map_mul,h,g,Finset.sum_range_succ',Finset.sum_mul]
    simp only [if_true,smul_zero,add_zero,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_smul_comm,pow_succ]
/-- An element that is invariant under every scaling is constant. -/
lemma scale_constant {x : Grass n} (h : ∀ t : ℂ, t ≠ 0 → subst (t • (1 : Matrix n n ℂ)) x=x) : x=body x • 1 := by
  have z : ∀ y : Grass n, subst ((0:ℂ) • (1 : Matrix n n ℂ)) y=body y • 1 := by
    intro y
    induction y using grass_induction with
    | one => simp
    | add a b ha hb => rw [map_add,ha,hb,map_add,add_smul]
    | smul c a ha => rw [map_smul,ha,map_smul,smul_smul]; rfl
    | mul a p ha =>
      rw [map_mul,map_mul,body_gen,mul_zero,zero_smul,subst_gen]; simp
  rw [← z x]
  obtain ⟨m,c,e⟩ := scale_expand x
  refine sub_eq_zero.mp (berezin_nondegenerate fun y => ?_)
  let f : ℂ → ℂ := fun t => berezinOn (subst (t • (1 : Matrix n n ℂ)) x*y)
  have cf : Continuous f := by
    have : f=fun t => ∑ i ∈ Finset.range m, t^i*berezinOn (c i*y) := by
      funext t; simp only [f,e,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
    rw [this]; fun_prop
  have cl : f=fun _ => berezinOn (x*y) :=
    Continuous.ext_on (dense_compl_singleton (0:ℂ)) cf continuous_const fun t ht => by simp only [f]; rw [h t ht]
  have := congrFun cl 0
  simp only [f] at this
  rw [sub_mul,map_sub,← this,sub_self]
lemma weight_scaled {f : Grass n →ₗ[ℂ] ℂ} {R : Matrix n n ℂ} (u : IsUnit R.det) (h : ∀ A, f (subst R A)=det R*f A) :
    subst R (weightOf f)=weightOf f := by
  refine weight_unique fun A => ?_
  have q : subst R (subst R⁻¹ A)=A := by rw [subst_comp,nonsing_inv_mul _ u,subst_one]
  have k := berezin_subst R (weightOf f*subst R⁻¹ A)
  rw [map_mul,q,← weightOf_spec,← h,q] at k
  exact k.symm
lemma scale_first (t : ℂ) : (first : Matrix n (n ⊕ n) ℂ)*fromBlocks (1 : Matrix n n ℂ) 0 0 (t • (1 : Matrix n n ℂ))=first := by
  ext i j; rcases j with j|j <;> simp [first,Matrix.mul_apply,fromCols,Matrix.one_apply]
lemma scale_second (t : ℂ) : (second : Matrix n (n ⊕ n) ℂ)*fromBlocks (1 : Matrix n n ℂ) 0 0 (t • (1 : Matrix n n ℂ))=(t • (1 : Matrix n n ℂ))*(second : Matrix n (n ⊕ n) ℂ) := by
  ext i j; rcases j with j|j <;> simp [second,Matrix.mul_apply,fromCols,Matrix.one_apply]
lemma slice_scale (g : Grass n) (t : ℂ) (A : Grass n) :
    slice (subst first g) (subst (t • (1 : Matrix n n ℂ)) A)=det (t • (1 : Matrix n n ℂ))*slice (subst first g) A := by
  have k := berezin_subst (fromBlocks (1 : Matrix n n ℂ) 0 0 (t • (1 : Matrix n n ℂ))) (subst second A*subst first g)
  rw [det_fromBlocks_zero₂₁,det_one,one_mul,map_mul] at k
  refine Eq.trans ?_ k
  have a : subst second (subst (t • (1 : Matrix n n ℂ)) A)=subst (fromBlocks (1 : Matrix n n ℂ) 0 0 (t • (1 : Matrix n n ℂ))) (subst second A) :=
    (subst_comp _ _ _).trans ((congrArg (fun R => subst R A) (scale_second t).symm).trans (subst_comp _ _ _).symm)
  have b : subst first g=subst (fromBlocks (1 : Matrix n n ℂ) 0 0 (t • (1 : Matrix n n ℂ))) (subst first g) :=
    ((subst_comp _ _ _).trans (congrArg (fun R => subst R g) (scale_first t))).symm
  exact congrArg berezinOn (congrArg₂ (·*·) a b)
/-- Integrating a function of the first half only gives a constant. -/
lemma partial_first (g : Grass n) : partialIntegral (subst first g)=body (partialIntegral (subst first g)) • 1 := by
  refine scale_constant fun t ht => weight_scaled ?_ (slice_scale g t)
  rw [det_smul,det_one,mul_one]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ ht)

/-! ## A Gaussian integral that does not vanish -/
/-- The product of the two generators with label `p`. -/
def couple (p : n) : Grass (n ⊕ n) := gen (Sum.inl p)*gen (Sum.inr p)
/-- `∏ (1 + θ_p η_p)` over a list. -/
def factors : List n → Grass (n ⊕ n)
  | [] => 1
  | p::l => factors l*(1+couple p)
lemma factors_free (l : List n) : ∀ q : n, q ∉ l → deriv (Sum.inl q) (factors l)=0 ∧ deriv (Sum.inr q) (factors l)=0 := by
  induction l with
  | nil => exact fun q _ => ⟨deriv_one _,deriv_one _⟩
  | cons p l ih =>
    intro q h
    rw [List.mem_cons,not_or] at h
    obtain ⟨a,b⟩ := ih q h.2
    have k : (Sum.inl q : n ⊕ n) ≠ Sum.inl p := fun e => h.1 (Sum.inl_injective e)
    have k' : (Sum.inr q : n ⊕ n) ≠ Sum.inr p := fun e => h.1 (Sum.inr_injective e)
    constructor <;> simp [factors,couple,mul_add,← mul_assoc,deriv_gen,a,b,k,k']
lemma factors_deriv {p : n} {l : List n} (h : p ∉ l) : deriv (Sum.inl p) (deriv (Sum.inr p) (factors (p::l)))=factors l := by
  obtain ⟨a,b⟩ := factors_free l p h
  simp [factors,couple,mul_add,← mul_assoc,deriv_gen,a,b]
/-- The list of both generators of each label. -/
def doubled : List n → List (n ⊕ n)
  | [] => []
  | p::l => Sum.inr p::Sum.inl p::doubled l
lemma factors_top {l : List n} (h : l.Nodup) : derivs (doubled l) (factors l)=1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.nodup_cons] at h
    change derivs (doubled l) (deriv (Sum.inl p) (deriv (Sum.inr p) (factors (p::l))))=1
    rw [factors_deriv h.1,ih h.2]
lemma couple_central (p : n) : couple p ∈ Central (n ⊕ n) := by
  refine central_of_even ?_
  have neg : ∀ q : n ⊕ n, subst (-1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) (gen q)=-gen q := fun q => by
    rw [subst_gen]; simp [Matrix.one_apply]
  unfold couple; rw [map_mul,neg,neg,neg_mul_neg]
lemma couple_body (p : n) : body (couple p)=0 := by unfold couple; rw [map_mul,body_gen,zero_mul]
lemma couple_exp (p : n) : grassExp (couple p)=1+couple p := by
  have sq : couple p*couple p=0 := by
    unfold couple
    rw [mul_assoc,← mul_assoc (gen (Sum.inr p)),gen_swap (Sum.inr p) (Sum.inl p),neg_mul,mul_neg,mul_assoc,gen_sq,mul_zero,mul_zero,neg_zero]
  rw [← exp_extend (couple_body p) (K:=Fintype.card (n ⊕ n)+2) (by omega),Finset.sum_range_succ',Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun k _ => by rw [pow_succ,pow_succ,mul_assoc,sq,mul_zero,smul_zero]]
  simp [add_comm]
lemma factors_exp (l : List n) : factors l=grassExp ((l.map couple).sum) ∧ (l.map couple).sum ∈ Central (n ⊕ n) ∧ body (l.map couple).sum=0 := by
  induction l with
  | nil =>
    refine ⟨?_,Subalgebra.zero_mem _,map_zero _⟩
    unfold factors grassExp
    rw [Finset.sum_range_succ']; simp
  | cons p l ih =>
    obtain ⟨a,b,c⟩ := ih
    refine ⟨?_,by rw [List.map_cons,List.sum_cons]; exact Subalgebra.add_mem _ (couple_central p) b,by rw [List.map_cons,List.sum_cons,map_add,couple_body,c,add_zero]⟩
    rw [List.map_cons,List.sum_cons,add_comm,exp_add b (couple_central p) c (couple_body p),couple_exp,← a]; rfl
/-- The matrix of `∑ θ_p η_p`. -/
def hyperbolic : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks (0 : Matrix n n ℂ) (1 : Matrix n n ℂ) (-1 : Matrix n n ℂ) (0 : Matrix n n ℂ)
lemma hyperbolic_ne : berezinOn (gaussianOn (hyperbolic (n:=n))) ≠ 0 := by
  have f : form (hyperbolic (n:=n))=((Finset.univ : Finset n).toList.map couple).sum := by
    rw [Finset.sum_map_toList]
    unfold form couple hyperbolic
    rw [Finset.smul_sum]
    simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,zero_smul,
      Finset.sum_const_zero,zero_add,add_zero,Matrix.one_apply,Matrix.neg_apply,ite_smul,one_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [neg_smul,ite_smul,one_smul,zero_smul,Finset.sum_neg_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [gen_swap (Sum.inr p) (Sum.inl p),neg_neg,← add_smul]; norm_num
  have e : gaussianOn (hyperbolic (n:=n))=factors (Finset.univ : Finset n).toList := by
    change grassExp (form _)=_
    rw [f,(factors_exp _).1]
  rw [e]
  intro z
  -- the coefficient of the product of all generators is a multiple of the Berezin integral
  let L := doubled (Finset.univ : Finset n).toList
  let g : Grass (n ⊕ n) →ₗ[ℂ] ℂ := body.toLinearMap ∘ₗ derivs L
  have len : ∀ l : List n, (doubled l).length=2*l.length := by
    intro l; induction l with
    | nil => rfl
    | cons p l ih => simp only [doubled,List.length_cons,ih]; ring
  have hg : ∀ (t : ℂ) A, g (subst (t • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) A)=det (t • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ))*g A := by
    intro t A
    have k := coefficient_diagonal (fun _ : n ⊕ n => t) L A
    rw [← smul_one_eq_diagonal] at k
    refine k.trans ?_
    rw [List.map_const',List.prod_replicate,len,Finset.length_toList,det_smul,det_one,mul_one,Fintype.card_sum,Finset.card_univ,two_mul]; rfl
  have w := scale_constant (x:=weightOf g) fun t ht => weight_scaled (by
    rw [det_smul,det_one,mul_one]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ ht)) (hg t)
  have k := weightOf_spec g (factors (Finset.univ : Finset n).toList)
  rw [w,smul_mul_assoc,one_mul,map_smul,z,smul_zero] at k
  have one : g (factors (Finset.univ : Finset n).toList)=1 := by
    change body (derivs _ _)=1
    rw [factors_top (Finset.nodup_toList _),map_one]
  rw [one] at k; exact one_ne_zero k
/-- The Gaussian integral of an invertible antisymmetric matrix does not vanish. -/
theorem gaussian_both {C : Matrix n n ℂ} (u : IsUnit C.det) (a : Cᵀ=-C) :
    body (partialIntegral (subst first (gaussianOn (-C)))) ≠ 0 ∧ berezinOn (gaussianOn C) ≠ 0 := by
  have R : ∃ R : Matrix (n ⊕ n) (n ⊕ n) ℂ, Rᵀ*fromBlocks (-C) 0 0 C*R=hyperbolic := by
    refine ⟨fromBlocks 1 (-((1/2:ℂ) • C⁻¹)) 1 ((1/2:ℂ) • C⁻¹),?_⟩
    have i : C*C⁻¹=1 := mul_nonsing_inv _ u
    have j : (C⁻¹)ᵀ*C=-1 := by
      rw [transpose_nonsing_inv,a]
      have : (-C)⁻¹*(-C)=1 := nonsing_inv_mul _ (by rw [det_neg]; exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))).mul u)
      rw [mul_neg] at this; exact neg_eq_iff_eq_neg.mp this
    unfold hyperbolic
    rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
    simp only [transpose_one,transpose_neg,transpose_smul,one_mul,mul_one,mul_zero,zero_add,add_zero,neg_mul,mul_neg,neg_neg,smul_mul_assoc,
      mul_smul_comm,i,j,smul_neg]
    congr 1
    · abel
    · rw [← add_smul]; norm_num
    · rw [← neg_add,← add_smul]; norm_num
    · abel
  obtain ⟨R,h⟩ := R
  have k := berezin_subst R (gaussianOn (fromBlocks (-C) 0 0 C))
  rw [gaussian_subst,h] at k
  have z : berezinOn (gaussianOn (fromBlocks (-C) 0 0 C)) ≠ 0 := fun e => hyperbolic_ne (by rw [k,e,mul_zero])
  have cen : subst second (gaussianOn C) ∈ Central (n ⊕ n) := by
    change subst second (grassExp (form C)) ∈ _
    rw [exp_subst _ (form_body C),subst_form]; exact exp_central (form_even _)
  rw [gaussian_blocks,Subalgebra.mem_center_iff.mp cen,partial_spec,partial_first,smul_mul_assoc,one_mul,map_smul,smul_eq_mul] at z
  exact ⟨left_ne_zero_of_mul z,right_ne_zero_of_mul z⟩
theorem gaussian_ne {C : Matrix n n ℂ} (u : IsUnit C.det) (a : Cᵀ=-C) :
    body (partialIntegral (subst first (gaussianOn (-C)))) ≠ 0 := (gaussian_both u a).1

lemma berezin_change {R M K : Matrix n n ℂ} (h : Rᵀ*M*R=K) (d : det R=1) (y : Grass n) :
    berezinOn (gaussianOn K*subst R y)=berezinOn (gaussianOn M*y) := by
  have k := berezin_subst R (gaussianOn M*y)
  rwa [d,one_mul,map_mul,gaussian_subst,h] at k
/-! ## The average -/
lemma shear_integral {K R : Matrix (n ⊕ n) (n ⊕ n) ℂ} {A B : Matrix n n ℂ} (h : Rᵀ*K*R=fromBlocks A 0 0 B) (d : det R=1) (y : Grass (n ⊕ n)) :
    berezinOn (gaussianOn K*y)=berezinOn (gaussianOn B*partialIntegral (subst first (gaussianOn A)*subst R y)) := by
  have k := berezin_subst R (gaussianOn K*y)
  rw [d,one_mul,map_mul,gaussian_subst,h,gaussian_blocks] at k
  refine k.symm.trans ?_
  have c1 : gaussianOn B ∈ Central n := exp_central (form_even _)
  have c2 : subst first (gaussianOn A) ∈ Central (n ⊕ n) := by
    change subst first (grassExp (form _)) ∈ _
    rw [exp_subst _ (form_body _),subst_form]; exact exp_central (form_even _)
  rw [← Subalgebra.mem_center_iff.mp c2,mul_assoc,partial_spec,Subalgebra.mem_center_iff.mp c1]

section Lattice
variable {N : ℕ+}
lemma field_unit : IsUnit (onSpin (N:=N) chargeConj).det := by
  have k : onSpin (N:=N) chargeConj*onSpin chargeConj=-1 := by
    have c : chargeConj*chargeConj=-(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [chargeConj,Matrix.mul_apply,Fin.sum_univ_four]
    rw [spin_mul,c,spin_neg,spin_one]
  have d := congrArg det k
  rw [det_mul,det_neg,det_one,mul_one] at d
  exact isUnit_of_mul_isUnit_left (by rw [d]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
/-- The substitution `σ = λ + ξ`. -/
def shear : Matrix (Component N ⊕ Component N) (Component N ⊕ Component N) ℂ := fromBlocks 1 1 0 1
lemma shear_kernel (cut : Lattice N) (U : GaugeField N) : (shear (N:=N))ᵀ*kernel cut U*shear=
    fromBlocks (-onSpin chargeConj) 0 0 (onSpin chargeConj*overlap cut U) := by
  unfold shear kernel
  rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_one,transpose_zero,one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add,neg_add_cancel]
  congr 1; noncomm_ring
/-- The average over the Gaussian variable, before normalization. -/
def rawAverage : Grassmann N →ₗ[ℂ] Grassmann N :=
  partialIntegral ∘ₗ LinearMap.mulLeft ℂ (subst first (gaussianOn (-onSpin chargeConj))) ∘ₗ (subst shear).toLinearMap ∘ₗ (subst first).toLinearMap
lemma raw_apply (A : Grassmann N) :
    rawAverage A=partialIntegral (subst first (gaussianOn (-onSpin chargeConj))*subst shear (subst first A)) := rfl
lemma raw_one : rawAverage (1 : Grassmann N)=body (partialIntegral (subst first (gaussianOn (-onSpin (N:=N) chargeConj)))) • 1 := by
  rw [raw_apply,map_one,map_one,mul_one]
  exact partial_first (gaussianOn (-onSpin (N:=N) chargeConj))
lemma shear_det : det (shear (N:=N))=1 := by unfold shear; rw [det_fromBlocks_zero₂₁,det_one,one_mul]
lemma fiber_apply (cut : Lattice N) (U : GaugeField N) (A : Grassmann N) :
    fiber cut U A=berezinOn (gaussianOn (kernel cut U)*subst first A) := rfl
lemma fiber_raw (cut : Lattice N) (U : GaugeField N) (A : Grassmann N) :
    fiber cut U A=berezinOn (gaussianOn (onSpin chargeConj*overlap cut U)*rawAverage A) := by
  have k := shear_integral (shear_kernel cut U) shear_det (subst first A)
  rw [fiber_apply,k,raw_apply]
/-- **The average over the Gaussian variable.** The integral `fiber` is a constant times the original integral of the
average, which does not depend on the gauge field. -/
theorem fiber_average : ∃ (c : ℂ) (E : Grassmann N →ₗ[ℂ] Grassmann N), c ≠ 0 ∧ E 1=1 ∧ ∀ (cut : Lattice N) (U : GaugeField N) A,
    fiber cut U A=c*berezin (gaussian (onSpin chargeConj*overlap cut U)*E A) := by
  have h := gaussian_ne (field_unit (N:=N)) charge_transpose
  refine ⟨_,(body (partialIntegral (subst first (gaussianOn (-onSpin (N:=N) chargeConj)))))⁻¹ • rawAverage,h,?_,fun cut U A => ?_⟩
  · rw [LinearMap.smul_apply,raw_one,smul_smul,inv_mul_cancel₀ h,one_smul]
  · rw [fiber_raw,LinearMap.smul_apply,mul_smul_comm,map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ h,one_mul]; rfl

/-- The entries of `C D` are continuous on the support of the weight. -/
lemma pair_continuous (cut : Lattice N) (p q) :
    ContinuousOn (fun U : GaugeField (N*2) => (onSpin chargeConj*overlap cut (fermionLinks U) : FieldOp N) p q) {U | Regular (fermionLinks U)} := by
  have o : ContinuousOn (fun U : GaugeField (N*2) => onSpin chargeConj*overlap cut (fermionLinks U)) {U | Regular (fermionLinks U)} :=
    continuousOn_const.mul ((overlap_continuous cut).comp links_continuous.continuousOn fun _ h => h)
  exact fun U h => (continuous_id.matrix_elem p q).continuousAt.comp_continuousWithinAt (o U h)
/-- The lattice theory itself: the weight `w` and the integral over the massless gluino with the overlap operator. -/
def lattice (cut : Lattice N) (w : Weight N) : Theory N where
  measure := gaugeMeasure (N*2)
  finite := inferInstance
  gluino U := (w.density U : ℂ) • berezin ∘ₗ LinearMap.mulLeft ℂ (gaussian (onSpin chargeConj*overlap cut (fermionLinks U)))
  integrable A := by
    classical
    let M : GaugeField (N*2) → FieldOp N := fun U => of fun p q =>
      {U | Regular (fermionLinks U)}.indicator (fun U => (onSpin chargeConj*overlap cut (fermionLinks U) : FieldOp N) p q) U
    have g : Tame fun U => gaussianOn (M U) := tame_gaussian fun p q => mask_measurable (pair_continuous cut p q)
    have d : ∃ C, ∀ U, ‖(w.density U:ℂ)‖ ≤ C := continuous_bounded (Complex.continuous_ofReal.comp w.continuous)
    obtain ⟨a,C,hC⟩ := (g.smul (Complex.measurable_ofReal.comp w.continuous.measurable) d) (berezinOn ∘ₗ LinearMap.mulRight ℂ A)
    refine (MeasureTheory.Integrable.of_bound a.aestronglyMeasurable C (MeasureTheory.ae_of_all _ hC)).congr (MeasureTheory.ae_of_all _ fun U => ?_)
    by_cases h : w.density U=0
    · simp [h]
    have e : M U=onSpin chargeConj*overlap cut (fermionLinks U) := by
      ext p q
      exact Set.indicator_of_mem (s:={U | Regular (fermionLinks U)}) (w.regular U h) (fun U => (onSpin chargeConj*overlap cut (fermionLinks U) : FieldOp N) p q)
    simp only [Function.comp_apply,e,map_smul,LinearMap.smul_apply]
    rfl
lemma rotate_skew (t : Lattice N → SU2) (U : GaugeField N) (cut : Lattice N) (h : Regular U) :
    (rotate t)ᵀ*(onSpin chargeConj*overlap cut (gaugeTransform t U))*rotate t=onSpin chargeConj*overlap cut U := by
  have o : (rotate t)ᵀ*rotate t=1 := by rw [rotate_transpose]; exact (rotate_mem t).1
  calc _ = (rotate t)ᵀ*(onSpin chargeConj*(overlap cut (gaugeTransform t U)*rotate t)) := by noncomm_ring
    _ = (rotate t)ᵀ*((onSpin chargeConj*rotate t)*overlap cut U) := by rw [overlap_gauge cut U t h]; noncomm_ring
    _ = ((rotate t)ᵀ*rotate t)*(onSpin chargeConj*overlap cut U) := by rw [rotate_spin]; noncomm_ring
    _ = _ := by rw [o,one_mul]
lemma rotate_one (t : Lattice N → SU2) : det (rotate t)=1 := by rw [← det_transpose,rotate_det]
lemma lattice_gauge (cut : Lattice N) (U : GaugeField N) (t : Lattice N → SU2) (h : Regular U) (y : Grassmann N) :
    berezinOn (gaussianOn (onSpin chargeConj*overlap cut U)*subst (rotate t) y)=
      berezinOn (gaussianOn (onSpin chargeConj*overlap cut (gaugeTransform t U))*y) :=
  berezin_change (rotate_skew t U cut h) (rotate_one t) y
theorem lattice_invariant (cut : Lattice N) (w : Weight N) : (lattice cut w).Invariant := by
  intro t O _
  unfold Theory.value lattice
  dsimp only
  refine Eq.trans ?_ ((gauge_preserves t).integral_comp (gauge_embedding t) _)
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun U => ?_)
  dsimp only
  rw [w.invariant]
  by_cases h : w.density U=0
  · simp [h]
  have k := lattice_gauge cut (fermionLinks U) (t ∘ fineSite) (w.regular U h) (O (gaugeTransform t U))
  rw [← links_gauge] at k
  exact congrArg (fun z : ℂ => (w.density U:ℂ)*z) k
/-- For the Wilson weight this is the integral in the target theorem. -/
theorem lattice_value (β : ℝ) (c : SU2 → ℝ) (w : Weight N) (h : w.density=wilsonWeight β c) (O : GaugeField (N*2) → Grassmann N) :
    (lattice (fun _ => ((N.val/2 : ℕ) : ZMod N.val)) w).value O=latticeIntegral β c O := by
  unfold Theory.value lattice latticeIntegral
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun U => ?_)
  dsimp only
  rw [h]; rfl
/-- The value of the averaged theory is a constant times the lattice integral of the averaged observable. -/
theorem original_lattice : ∃ (c : ℂ) (E : Grassmann N →ₗ[ℂ] Grassmann N), c ≠ 0 ∧ E 1=1 ∧ ∀ (cut : Lattice N) (w : Weight N) O,
    (original cut w).value O=c*(lattice cut w).value fun U => E (O U) := by
  obtain ⟨c,E,hc,e,h⟩ := fiber_average (N:=N)
  refine ⟨c,E,hc,e,fun cut w O => ?_⟩
  unfold Theory.value
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun U => ?_)
  change (w.density U:ℂ)*fiber cut (fermionLinks U) (O U)=c*((w.density U:ℂ)*berezin _)
  rw [h]; exact mul_left_comm _ _ _
end Lattice
end
end Paper
