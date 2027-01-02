import TargetPressureFinite.DualityCore
import Mathlib.RingTheory.Nilpotent.Exp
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
end
end Paper
