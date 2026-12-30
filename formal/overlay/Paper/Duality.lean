import Paper.Tame

/-! # Duality of the Berezin integral

Every linear functional on the Grassmann algebra is the Berezin integral against exactly one element, its weight. -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Module CliffordAlgebra
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma gen_swap (p q : n) : (gen p : Grass n)*gen q=-(gen q*gen p) := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
lemma gen_sq (p : n) : (gen p : Grass n)*gen p=0 := ExteriorAlgebra.ι_sq_zero _
/-- The derivative from the right with respect to `θ_p`. -/
def deriv (p : n) : Grass n →ₗ[ℂ] Grass n := (contractRight (Q:=(0:QuadraticForm ℂ (n → ℂ)))).flip (LinearMap.proj p)
lemma deriv_one (p : n) : deriv p (1 : Grass n)=0 := contractRight_one ..
lemma deriv_gen (p q : n) (x : Grass n) : deriv p (x*gen q)=(if p=q then x else 0)-deriv p x*gen q := by
  have h := contractRight_mul_ι (Q:=(0:QuadraticForm ℂ (n → ℂ))) (LinearMap.proj p) (Pi.single q 1) x
  refine h.trans ?_
  change (Pi.single q (1:ℂ) : n → ℂ) p • x-_=_
  by_cases k : p=q
  · subst k; simp only [Pi.single_eq_same,one_smul,if_true]; rfl
  · simp only [Pi.single_eq_of_ne k,zero_smul,if_neg k]; rfl
/-- The ordered product of generators. -/
def word (l : List n) : Grass n := (l.map gen).prod
lemma word_append (l k : List n) : word (l++k)=word l*word k := by simp [word]
lemma word_single (p : n) : word [p]=(gen p : Grass n) := by simp [word]
lemma word_swap (p : n) (l : List n) : word l*gen p=(-1:ℂ)^l.length • (gen p*word l) := by
  induction l with
  | nil => simp [word]
  | cons q l ih =>
    have e : word (q::l)=gen q*word l := by simp [word]
    rw [e,mul_assoc,ih,mul_smul_comm,← mul_assoc,gen_swap q p,List.length_cons,pow_succ,mul_neg_one,neg_smul,neg_mul,smul_neg,mul_assoc]
lemma word_kill {p : n} {l : List n} (h : p ∈ l) : word l*gen p=0 := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  have e : word (a++p::b)=word a*(gen p*word b) := by simp [word]
  rw [e,mul_assoc,mul_assoc,word_swap,mul_smul_comm,← mul_assoc (gen p),gen_sq,zero_mul,smul_zero,mul_zero]
lemma deriv_word {p : n} {l : List n} (h : p ∉ l) (y : Grass n) : deriv p (y*word l)=(-1:ℂ)^l.length • (deriv p y*word l) := by
  induction l using List.reverseRecOn with
  | nil => simp [word]
  | append_singleton l q ih =>
    rw [List.mem_append,not_or,List.mem_singleton] at h
    rw [word_append,word_single,← mul_assoc,deriv_gen,if_neg h.2,ih h.1,List.length_append,List.length_singleton,pow_succ,mul_neg_one,neg_smul,
      smul_mul_assoc,zero_sub,mul_assoc]
lemma word_of_killed {x : Grass n} {l : List n} (nd : l.Nodup) (h : ∀ p ∈ l, x*gen p=0) : ∃ y, x=y*word l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨x,by simp [word]⟩
  | append_singleton l q ih =>
    rw [List.nodup_append] at nd
    obtain ⟨y,hy⟩ := ih nd.1 fun p hp => h p (List.mem_append_left _ hp)
    have m : q ∉ l := fun k => nd.2.2 q k q (List.mem_singleton_self _) rfl
    have a := congrArg (deriv q) (h q (List.mem_append_right _ (List.mem_singleton_self _)))
    rw [deriv_gen,if_pos rfl,map_zero,sub_eq_zero] at a
    refine ⟨(-1:ℂ)^l.length • deriv q y,?_⟩
    rw [a]; nth_rw 1 [hy]
    rw [deriv_word m,word_append,word_single,smul_mul_assoc,smul_mul_assoc,mul_assoc]
/-- The product of all generators. -/
def top : Grass n := word (List.ofFn (Fintype.equivFin n).symm)
lemma mem_top (p : n) : p ∈ List.ofFn (Fintype.equivFin n).symm := List.mem_ofFn.mpr ⟨Fintype.equivFin n p,by simp⟩
lemma top_kill (y : Grass n) : top*y=ExteriorAlgebra.algebraMapInv y • top := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap r => rw [ExteriorAlgebra.algebraMap_leftInverse,← Algebra.commutes,Algebra.smul_def]
  | ι v =>
    rw [ExteriorAlgebra.algebraMapInv,ExteriorAlgebra.lift_ι_apply,LinearMap.zero_apply,zero_smul]
    have e : ExteriorAlgebra.ι ℂ v=∑ p, v p • gen p := by
      conv_lhs => rw [show v=∑ p, v p • Pi.single p (1:ℂ) by rw [← pi_eq_sum_univ']]
      rw [map_sum]; simp only [map_smul]; rfl
    rw [e,Finset.mul_sum]
    exact Finset.sum_eq_zero fun p _ => by rw [mul_smul_comm]; unfold top; rw [word_kill (mem_top p),smul_zero]
  | mul a b ha hb => rw [← mul_assoc,ha,smul_mul_assoc,hb,smul_smul,map_mul]
  | add a b ha hb => rw [mul_add,ha,hb,map_add,add_smul]
lemma kill_top (y : Grass n) : y*top=ExteriorAlgebra.algebraMapInv y • top := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap r => rw [ExteriorAlgebra.algebraMap_leftInverse,Algebra.smul_def]
  | ι v =>
    rw [ExteriorAlgebra.algebraMapInv,ExteriorAlgebra.lift_ι_apply,LinearMap.zero_apply,zero_smul]
    have e : ExteriorAlgebra.ι ℂ v=∑ p, v p • gen p := by
      conv_lhs => rw [show v=∑ p, v p • Pi.single p (1:ℂ) by rw [← pi_eq_sum_univ']]
      rw [map_sum]; simp only [map_smul]; rfl
    rw [e,Finset.sum_mul]
    refine Finset.sum_eq_zero fun p _ => ?_
    have k := (word_swap p (List.ofFn (Fintype.equivFin n).symm)).symm.trans (word_kill (mem_top p))
    rw [smul_mul_assoc]; unfold top
    rw [(smul_eq_zero.mp k).resolve_left (pow_ne_zero _ (by norm_num)),smul_zero]
  | mul a b ha hb => rw [mul_assoc,hb,mul_smul_comm,ha,smul_smul,map_mul,mul_comm]
  | add a b ha hb => rw [add_mul,ha,hb,map_add,add_smul]
theorem berezin_top : berezinOn (top : Grass n)=1 := by
  have h := ExteriorAlgebra.liftAlternating_apply_ιMulti (R:=ℂ)
    (fun k => if h : Fintype.card n = k then
      (Pi.basisFun ℂ n).det.domDomCongr ((Fintype.equivFin n).trans (finCongr h)) else 0)
    (fun i : Fin (Fintype.card n) => (Pi.single ((Fintype.equivFin n).symm i) 1 : n → ℂ))
  rw [ExteriorAlgebra.ιMulti_apply] at h
  have e : (top : Grass n)=(List.ofFn fun i => ExteriorAlgebra.ι ℂ (Pi.single ((Fintype.equivFin n).symm i) 1 : n → ℂ)).prod := by
    unfold top word; rw [List.map_ofFn]; rfl
  rw [e]
  refine h.trans ?_
  rw [dif_pos rfl]
  change (Pi.basisFun ℂ n).det (fun p => _) = 1
  convert (Pi.basisFun ℂ n).det_self using 2
  funext p; simp
/-- **The Berezin integral is a perfect pairing.** -/
theorem berezin_nondegenerate {x : Grass n} (h : ∀ z, berezinOn (x*z)=0) : x=0 := by
  by_contra k
  have s : ∀ l : List n, ∃ z, x*z ≠ 0 ∧ ∀ p ∈ l, x*z*gen p=0 := by
    intro l
    induction l with
    | nil => exact ⟨1,by simpa using k,by simp⟩
    | cons q l ih =>
      obtain ⟨z,hz,a⟩ := ih
      by_cases c : x*z*gen q=0
      · exact ⟨z,hz,fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ c) (a p)⟩
      · refine ⟨z*gen q,by rwa [← mul_assoc],fun p hp => ?_⟩
        rw [← mul_assoc,mul_assoc (x*z)]
        rcases List.mem_cons.mp hp with e | e
        · rw [e,gen_sq,mul_zero]
        · rw [gen_swap,mul_neg,← mul_assoc,a p e,zero_mul,neg_zero]
  obtain ⟨z,hz,a⟩ := s (List.ofFn (Fintype.equivFin n).symm)
  obtain ⟨y,hy⟩ := word_of_killed (List.nodup_ofFn.mpr (Fintype.equivFin n).symm.injective) a
  have b := h z
  change _=y*top at hy
  rw [hy,kill_top,map_smul,berezin_top,smul_eq_mul,mul_one] at b
  rw [hy,kill_top,b,zero_smul] at hz
  exact hz rfl
/-- The weight of a linear functional. -/
def gridPairing : Grass n →ₗ[ℂ] Module.Dual ℂ (Grass n) := (LinearMap.mul ℂ (Grass n)).compr₂ berezinOn
lemma pairs_bijective : Function.Bijective (gridPairing (n:=n)) := by
  have i : Function.Injective (gridPairing (n:=n)) := (injective_iff_map_eq_zero _).mpr fun x h =>
    berezin_nondegenerate fun z => LinearMap.congr_fun h z
  exact ⟨i,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).mp i⟩
/-- The element `w` with `f A = ∫ w A`. -/
def weightOf (f : Grass n →ₗ[ℂ] ℂ) : Grass n := (LinearEquiv.ofBijective _ pairs_bijective).symm f
lemma weightOf_spec (f : Grass n →ₗ[ℂ] ℂ) (A : Grass n) : f A=berezinOn (weightOf f*A) := by
  have := LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ pairs_bijective) f
  exact (LinearMap.congr_fun this A).symm
lemma weight_unique {f : Grass n →ₗ[ℂ] ℂ} {w : Grass n} (h : ∀ A, f A=berezinOn (w*A)) : w=weightOf f := by
  refine sub_eq_zero.mp (berezin_nondegenerate fun z => ?_)
  rw [sub_mul,map_sub,← h,← weightOf_spec,sub_self]
/-- A functional that is invariant under a substitution of determinant one has an invariant weight. -/
theorem weight_invariant {f : Grass n →ₗ[ℂ] ℂ} {R : Matrix n n ℂ} (d : det R=1) (h : ∀ A, f (subst R A)=f A) :
    subst R (weightOf f)=weightOf f := by
  refine weight_unique fun A => ?_
  have u : IsUnit R.det := by rw [d]; exact isUnit_one
  have e : subst R (subst R⁻¹ A)=A := by rw [subst_comp,nonsing_inv_mul _ u,subst_one]
  have k := berezin_subst R (weightOf f*subst R⁻¹ A)
  rw [d,one_mul,map_mul,e,← weightOf_spec,← h,e] at k
  exact k.symm
end
end Paper
