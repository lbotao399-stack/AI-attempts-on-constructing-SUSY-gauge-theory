import Paper.Duality

/-! # Coefficients, logarithms and rotations of Grassmann elements -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Module CliffordAlgebra
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma vector_gen (v : n → ℂ) : (ExteriorAlgebra.ι ℂ v : Grass n)=∑ p, v p • gen p := by
  conv_lhs => rw [show v=∑ p, v p • Pi.single p (1:ℂ) by rw [← pi_eq_sum_univ']]
  rw [map_sum]; simp only [map_smul]; rfl
lemma grass_induction {P : Grass n → Prop} (one : P 1) (add : ∀ x y, P x → P y → P (x+y)) (smul : ∀ (c:ℂ) x, P x → P (c • x))
    (mul : ∀ x p, P x → P (x*gen p)) (x : Grass n) : P x := by
  refine CliffordAlgebra.right_induction (Q:=(0:QuadraticForm ℂ (n → ℂ))) (P:=P) (fun r => ?_) add (fun v x hx => ?_) x
  · rw [Algebra.algebraMap_eq_smul_one]; exact smul _ _ one
  · change P (x*ExteriorAlgebra.ι ℂ v)
    rw [vector_gen,Finset.mul_sum]
    refine Finset.sum_induction _ P add (by simpa using smul 0 1 one) fun p _ => ?_
    rw [mul_smul_comm]; exact smul _ _ (mul x p hx)

/-- The constant term. -/
def body : Grass n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
lemma body_gen (p : n) : body (gen p : Grass n)=0 := by
  unfold body gen; rw [ExteriorAlgebra.algebraMapInv,ExteriorAlgebra.lift_ι_apply]; rfl
lemma body_subst {m : Type*} [Fintype m] [DecidableEq m] (R : Matrix n m ℂ) (x : Grass n) : body (subst R x)=body x := by
  induction x using grass_induction with
  | one => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul c x hx => rw [map_smul,map_smul,map_smul,hx]
  | mul x p hx => rw [map_mul,map_mul,map_mul,body_gen,subst_gen,map_sum]; simp [body_gen]

/-- The coefficient that belongs to a list of generators: the constant term of the iterated derivative. -/
def derivs : List n → Grass n →ₗ[ℂ] Grass n
  | [] => LinearMap.id
  | p::l => derivs l ∘ₗ deriv p
def coefficient (l : List n) (x : Grass n) : ℂ := body (derivs l x)
lemma coefficient_pair {p q : n} (h : p ≠ q) : coefficient [q,p] (gen p*gen q : Grass n)=1 := by
  have e : (gen p : Grass n)=1*gen p := (one_mul _).symm
  have a : deriv q (gen p : Grass n)=0 := by rw [e,deriv_gen,if_neg h.symm,deriv_one,zero_mul,sub_zero]
  have b : deriv p (gen p : Grass n)=1 := by nth_rw 1 [e]; rw [deriv_gen,if_pos rfl,deriv_one,zero_mul,sub_zero]
  change body (deriv p (deriv q (gen p*gen q)))=1
  rw [deriv_gen,if_pos rfl,a,zero_mul,sub_zero,b,map_one]
lemma subst_diagonal (r : n → ℂ) (p : n) : subst (diagonal r) (gen p)=r p • gen p := by
  rw [subst_gen]; simp [diagonal_apply]
lemma deriv_diagonal (r : n → ℂ) (p : n) (x : Grass n) : deriv p (subst (diagonal r) x)=r p • subst (diagonal r) (deriv p x) := by
  induction x using grass_induction with
  | one => rw [map_one,deriv_one,map_zero,smul_zero]
  | add x y hx hy => simp only [map_add,hx,hy,smul_add]
  | smul c x hx => simp only [map_smul,hx]; rw [smul_comm]
  | mul x q hx =>
    rw [map_mul,subst_diagonal,mul_smul_comm,map_smul,deriv_gen,deriv_gen,hx,map_sub,map_mul,subst_diagonal]
    split_ifs with h
    · subst h; simp only [smul_sub,smul_mul_assoc,mul_smul_comm]
    · simp only [smul_sub,smul_mul_assoc,mul_smul_comm,map_zero,smul_zero]; rw [smul_comm]
lemma derivs_diagonal (r : n → ℂ) (l : List n) : ∀ x, derivs l (subst (diagonal r) x)=(l.map r).prod • subst (diagonal r) (derivs l x) := by
  induction l with
  | nil => intro x; simp [derivs]
  | cons p l ih =>
    intro x
    change derivs l (deriv p _)=_
    rw [deriv_diagonal,map_smul,ih,smul_smul]; simp [derivs]
/-- A diagonal rotation multiplies each coefficient by the product of its phases. -/
theorem coefficient_diagonal (r : n → ℂ) (l : List n) (x : Grass n) :
    coefficient l (subst (diagonal r) x)=(l.map r).prod*coefficient l x := by
  unfold coefficient; rw [derivs_diagonal,map_smul,body_subst,smul_eq_mul]

/-! ## Exponentials -/
/-- The exponential series; it is finite on elements without constant term. -/
def grassExp (x : Grass n) : Grass n := ∑ k ∈ Finset.range (Fintype.card n+1), (k.factorial:ℂ)⁻¹ • x^k
lemma swap_involute (y : Grass n) (p : n) : y*gen p=gen p*subst (-1 : Matrix n n ℂ) y := by
  have neg : ∀ q : n, subst (-1 : Matrix n n ℂ) (gen q)=-gen q := fun q => by
    rw [subst_gen]; simp [Matrix.one_apply]
  induction y using grass_induction with
  | one => simp
  | add x y hx hy => rw [add_mul,map_add,mul_add,hx,hy]
  | smul c x hx => rw [smul_mul_assoc,map_smul,mul_smul_comm,hx]
  | mul x q hx => rw [mul_assoc,gen_swap,mul_neg,← mul_assoc,hx,map_mul,neg,mul_neg,mul_neg,mul_assoc]
lemma word_repeat {l : List n} (h : ¬ l.Nodup) : word l=0 := by
  induction l using List.reverseRecOn with
  | nil => exact absurd List.nodup_nil h
  | append_singleton l q ih =>
    rw [word_append,word_single]
    by_cases d : l.Nodup
    · by_cases m : q ∈ l
      · exact word_kill m
      · refine absurd ?_ h
        exact List.nodup_append.mpr ⟨d,List.nodup_singleton q,fun a ha b hb e => m (by rw [← List.mem_singleton.mp hb,← e]; exact ha)⟩
    · rw [ih d,zero_mul]
lemma word_long {l : List n} (h : Fintype.card n < l.length) : word l=0 :=
  word_repeat fun d => absurd (List.Nodup.length_le_card d) (by omega)
lemma body_split {x : Grass n} (h : body x=0) : ∃ y : n → Grass n, x=∑ p, gen p*y p := by
  have k : ∀ x : Grass n, ∃ y : n → Grass n, x=body x • 1+∑ p, gen p*y p := by
    intro x
    induction x using grass_induction with
    | one => exact ⟨0,by simp⟩
    | add x y hx hy =>
      obtain ⟨a,ha⟩ := hx; obtain ⟨b,hb⟩ := hy
      refine ⟨a+b,?_⟩
      nth_rw 1 [ha,hb]; simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,map_add,add_smul]; abel
    | smul c x hx =>
      obtain ⟨a,ha⟩ := hx
      refine ⟨c • a,?_⟩
      nth_rw 1 [ha]; simp only [Pi.smul_apply,mul_smul_comm,smul_add,map_smul,smul_smul,smul_eq_mul,Finset.smul_sum]
    | mul x q hx =>
      obtain ⟨a,ha⟩ := hx
      refine ⟨fun p => a p*gen q+if p=q then body x • 1 else 0,?_⟩
      nth_rw 1 [ha]
      simp only [map_mul,body_gen,mul_zero,zero_smul,zero_add,add_mul,Finset.sum_mul,mul_add,Finset.sum_add_distrib,mul_ite,Finset.sum_ite_eq',
        Finset.mem_univ,if_true,mul_assoc,smul_mul_assoc,one_mul,mul_smul_comm,mul_one]
      abel
  obtain ⟨y,e⟩ := k x
  exact ⟨y,by rw [h,zero_smul,zero_add] at e; exact e⟩
lemma power_span {x : Grass n} (h : body x=0) (k : ℕ) : x^k ∈ Submodule.span ℂ {z : Grass n | ∃ l : List n, l.length=k ∧ ∃ y, z=word l*y} := by
  obtain ⟨y,hy⟩ := body_split h
  induction k with
  | zero => exact Submodule.subset_span ⟨[],rfl,1,by simp [word]⟩
  | succ k ih =>
    rw [pow_succ]
    refine Submodule.span_induction (p:=fun z _ => z*x ∈ _) ?_ (by simp) (fun a b _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha) ih
    rintro _ ⟨l,hl,z,rfl⟩
    rw [hy,Finset.mul_sum]
    refine Submodule.sum_mem _ fun p _ => Submodule.subset_span ⟨l++[p],by simp [hl],subst (-1 : Matrix n n ℂ) z*y p,?_⟩
    rw [word_append,word_single,mul_assoc,← mul_assoc z,swap_involute]; simp only [mul_assoc]
lemma power_zero {x : Grass n} (h : body x=0) : x^(Fintype.card n+1)=0 := by
  have s : {z : Grass n | ∃ l : List n, l.length=Fintype.card n+1 ∧ ∃ y, z=word l*y} ⊆ {0} := by
    rintro _ ⟨l,hl,y,rfl⟩
    rw [word_long (by omega),zero_mul]; rfl
  have := Submodule.span_mono s (power_span h (Fintype.card n+1))
  simpa using this
/-- In a commutative algebra every element `1+x` with `x` nilpotent is an exponential. -/
lemma exists_log {R : Type*} [CommRing R] [Algebra ℚ R] : ∀ (m : ℕ) (x : R), x^m=0 → ∃ s, IsNilpotent s ∧ IsNilpotent.exp s=1+x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx
    rcases Nat.lt_or_ge m 2 with h | h
    · refine ⟨0,IsNilpotent.zero,?_⟩
      have : x=0 := by
        have := pow_eq_zero_of_le (show m ≤ 1 by omega) hx
        simpa using this
      rw [IsNilpotent.exp_zero,this,add_zero]
    have nx : IsNilpotent x := ⟨m,hx⟩
    obtain ⟨q,hq⟩ : ∃ q, IsNilpotent.exp (-x)=1-x+x^2*q := by
      have e := IsNilpotent.exp_eq_sum (a:=-x) (k:=m+2) (by rw [neg_pow,pow_eq_zero_of_le (by omega) hx,mul_zero])
      rw [Finset.sum_range_succ',Finset.sum_range_succ'] at e
      have d : x^2 ∣ ∑ k ∈ Finset.range m, ((k+1+1).factorial:ℚ)⁻¹ • (-x)^(k+1+1) := by
        refine Finset.dvd_sum fun k _ => ?_
        rw [Algebra.smul_def]
        refine Dvd.dvd.mul_left ?_ _
        exact ⟨(-1)^(k+2)*x^k,by rw [neg_pow]; ring⟩
      obtain ⟨q,hq⟩ := d
      refine ⟨q,?_⟩
      rw [e,hq]; simp; ring
    obtain ⟨s,hs,es⟩ := ih ((m+1)/2) (by omega) (x^2*(q-1+x*q)) (by
      rw [mul_pow,← pow_mul,pow_eq_zero_of_le (by omega) hx,zero_mul])
    refine ⟨s+x,(Commute.all s x).isNilpotent_add hs nx,?_⟩
    rw [IsNilpotent.exp_add_of_commute (Commute.all _ _) hs nx,es]
    have i := IsNilpotent.exp_neg_mul_exp_self nx
    have : 1+x^2*(q-1+x*q)=(1+x)*IsNilpotent.exp (-x) := by rw [hq]; ring
    rw [this,mul_assoc,i,mul_one]
/-- Elements that commute with everything. All even elements have this property. -/
abbrev Central (n : Type*) [Fintype n] [DecidableEq n] := Subalgebra.center ℂ (Grass n)
instance : CommRing (Central n) := inferInstanceAs (CommRing (Subalgebra.center ℂ (Grass n)))
abbrev rational : Algebra ℚ (Central n) := Algebra.compHom (Central n) (algebraMap ℚ ℂ)
attribute [local instance] rational
lemma central_power {x : Central n} (h : body x.val=0) : x^(Fintype.card n+1)=0 := Subtype.ext (by simpa using power_zero h)
lemma central_exp {x : Central n} (h : body x.val=0) : (IsNilpotent.exp x).val=grassExp x.val := by
  rw [IsNilpotent.exp_eq_sum (central_power h)]
  unfold grassExp
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ((algebraMap ℚ ℂ ((k.factorial:ℚ)⁻¹)) • x^k : Central n).val=_
  rw [map_inv₀,map_natCast]; rfl
lemma central_of_even {x : Grass n} (h : subst (-1 : Matrix n n ℂ) x=x) : x ∈ Central n := by
  refine Subalgebra.mem_center_iff.mpr fun y => ?_
  induction y using grass_induction with
  | one => simp
  | add a b ha hb => rw [add_mul,mul_add,ha,hb]
  | smul c a ha => rw [smul_mul_assoc,mul_smul_comm,ha]
  | mul a p ha =>
    have k := swap_involute x p
    rw [h] at k
    rw [mul_assoc,← k,← mul_assoc,ha,mul_assoc]
lemma body_nilpotent {x : Central n} (h : IsNilpotent x) : body x.val=0 := by
  obtain ⟨k,hk⟩ := h
  have := congrArg (fun y : Central n => body y.val) hk
  simp only [SubmonoidClass.coe_pow,map_pow,ZeroMemClass.coe_zero,map_zero] at this
  exact pow_eq_zero_iff (fun z => by rw [z,pow_zero] at this; exact one_ne_zero this) |>.mp this
/-- An even element with constant term `c ≠ 0` is `c` times an exponential. -/
theorem interaction_exists {w : Grass n} (h : subst (-1 : Matrix n n ℂ) w=w) (b : body w ≠ 0) :
    ∃ S ∈ Central n, body S=0 ∧ w=body w • grassExp S := by
  have mw := central_of_even h
  let x : Central n := (body w)⁻¹ • ⟨w,mw⟩-1
  have hx : body x.val=0 := by
    change body ((body w)⁻¹ • w-1)=0
    rw [map_sub,map_smul,map_one,smul_eq_mul,inv_mul_cancel₀ b,sub_self]
  obtain ⟨s,hs,es⟩ := exists_log _ x (central_power hx)
  have b0 := body_nilpotent hs
  refine ⟨s.val,s.property,b0,?_⟩
  rw [← central_exp b0,es]
  change w=body w • (1+((body w)⁻¹ • w-1))
  rw [add_sub_cancel,smul_smul,mul_inv_cancel₀ b,one_smul]
/-- The exponent is unique. -/
theorem interaction_unique {S T : Grass n} (hS : S ∈ Central n) (hT : T ∈ Central n) (bS : body S=0) (bT : body T=0)
    (h : grassExp S=grassExp T) : S=T := by
  let s : Central n := ⟨S,hS⟩; let t : Central n := ⟨T,hT⟩
  have ns : IsNilpotent s := ⟨_,central_power bS⟩
  have nt : IsNilpotent t := ⟨_,central_power bT⟩
  have e : IsNilpotent.exp s=IsNilpotent.exp t := Subtype.ext ((central_exp (x:=s) bS).trans (h.trans (central_exp (x:=t) bT).symm))
  have nd : IsNilpotent (s-t) := (Commute.all s t).isNilpotent_sub ns nt
  have one : IsNilpotent.exp (s-t)=1 := by
    rw [sub_eq_add_neg,IsNilpotent.exp_add_of_commute (Commute.all _ _) ns nt.neg,e,IsNilpotent.exp_mul_exp_neg_self nt]
  have d0 : body (s-t).val=0 := by change body (S-T)=0; rw [map_sub,bS,bT,sub_zero]
  obtain ⟨q,hq⟩ : ∃ q : Central n, IsNilpotent.exp (s-t)=1+(s-t)*(1+(s-t)*q) := by
    have k := IsNilpotent.exp_eq_sum (a:=s-t) (k:=Fintype.card n+1+2) (pow_eq_zero_of_le (by omega) (central_power d0))
    rw [Finset.sum_range_succ',Finset.sum_range_succ'] at k
    have dv : (s-t)^2 ∣ ∑ k ∈ Finset.range (Fintype.card n+1), ((k+1+1).factorial:ℚ)⁻¹ • (s-t)^(k+1+1) := by
      refine Finset.dvd_sum fun k _ => ?_
      rw [Algebra.smul_def]
      exact Dvd.dvd.mul_left ⟨(s-t)^k,by ring⟩ _
    obtain ⟨q,hq⟩ := dv
    refine ⟨q,?_⟩
    rw [k,hq]; simp; ring
  rw [hq] at one
  have z : (s-t)*(1+(s-t)*q)=0 := by linear_combination one
  have u : IsUnit (1+(s-t)*q) := ((Commute.all _ q).isNilpotent_mul_right nd).isUnit_one_add
  have r := (u.mul_left_eq_zero).mp z
  exact congrArg Subtype.val (sub_eq_zero.mp r)
lemma subst_exp (R : Matrix n n ℂ) (x : Grass n) : subst R (grassExp x)=grassExp (subst R x) := by
  unfold grassExp; rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul,map_pow]
/-- A symmetry of the weight is a symmetry of the exponent. -/
theorem interaction_invariant {R : Matrix n n ℂ} (u : IsUnit R.det) {S w : Grass n} {c : ℂ} (hc : c ≠ 0) (hS : S ∈ Central n) (b : body S=0)
    (e : w=c • grassExp S) (h : subst R w=w) : subst R S=S := by
  refine interaction_unique (Subalgebra.mem_center_iff.mpr fun y => ?_) hS (by rw [body_subst,b]) b ?_
  · have k : subst R (subst R⁻¹ y)=y := by rw [subst_comp,nonsing_inv_mul _ u,subst_one]
    rw [← k,← map_mul,← map_mul,Subalgebra.mem_center_iff.mp hS]
  · rw [← subst_exp]
    rw [e,map_smul] at h
    exact smul_right_injective _ hc h
end
end Paper
