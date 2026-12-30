import YM.CF.Hake.Pane
import YM.CF.Fock.Line
import YM.CF.Fock.Semig
import YM.CF.Fock.Snow
import YM.CF.Index.Split

/-! # Fermion number modulo four

The rotation of all fermion fields by `i` multiplies a field monomial by `i ^ charge`.
If two states carry the same power of `i`, then in any operator that maps the first
state to the second, the monomials whose charge is not a multiple of four can be dropped. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Hake
open Finset Fock Lattice NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators InnerProductSpace
attribute [local instance] opCStarAlgebra
variable {n : Type*} [LinearOrder n] [Fintype n]

/-- The rotation of every one-particle state by `i`. -/
def quarter (n : Type*) [LinearOrder n] [Fintype n] : Op n := Complex.I • 1
lemma quarter_act (x : Ket n) : acts (quarter n) x=Complex.I • x := by rw [quarter,act_smul,act_one]
lemma quarter_star (x : Ket n) : acts (star (quarter n)) x=(-Complex.I) • x := by
  rw [quarter,star_smul,star_one,act_smul,act_one]; simp
lemma quarter_comm (A : Op n) : quarter n*A=A*quarter n := by simp [quarter]
lemma quarter_create (x : Ket n) : quant (quarter n)*create x=Complex.I • (create x*quant (quarter n)) := by
  rw [quant_create,quarter_act,map_smul,Algebra.smul_mul_assoc]
lemma quarter_remove (x : Ket n) : quant (quarter n)*remove x=(-Complex.I) • (remove x*quant (quarter n)) := by
  have h := quant_ann (quarter n) (Complex.I • x)
  rw [quarter_star,smul_smul] at h
  rw [show -Complex.I*Complex.I=1 by rw [neg_mul,Complex.I_mul_I,neg_neg],one_smul] at h
  rw [← h,show remove (Complex.I • x)=(-Complex.I) • remove x by simp [remove,map_smul],Algebra.smul_mul_assoc]

/-- The product of the listed field operators. -/
abbrev word (D : List (Oboe n)) : FC n := (D.map bell).prod
/-- The number of creation operators minus the number of annihilation operators. -/
def charge (D : List (Oboe n)) : ℤ := (D.map fun i => if i.1 then (1:ℤ) else -1).sum
/-- The monomial is invariant under the rotation of the fermion fields by `i`. -/
def Level (D : List (Oboe n)) : Prop := (4:ℤ) ∣ charge D
instance (D : List (Oboe n)) : Decidable (Level D) := inferInstanceAs (Decidable (_ ∣ _))
omit [LinearOrder n] [Fintype n] in
lemma charge_length (D : List (Oboe n)) : (2:ℤ) ∣ charge D-D.length := by
  induction D with
  | nil => simp [charge]
  | cons i D ih =>
    obtain ⟨k,h⟩ := ih
    have e : charge (i::D)=(if i.1 then (1:ℤ) else -1)+charge D := by simp [charge]
    rw [e,List.length_cons]; push_cast
    split <;> [exact ⟨k,by linarith⟩; exact ⟨k-1,by linarith⟩]
omit [LinearOrder n] [Fintype n] in
lemma Level.even {D : List (Oboe n)} (h : Level D) : Even D.length := by
  obtain ⟨k,e⟩ := charge_length D; obtain ⟨l,g⟩ := h
  rw [← Int.even_coe_nat]; exact ⟨2*l-k,by linarith⟩
lemma quarter_bell (i : Oboe n) : quant (quarter n)*bell i=Complex.I^(if i.1 then (1:ℤ) else -1) • (bell i*quant (quarter n)) := by
  rcases i with ⟨b,i⟩; cases b
  · have h := quarter_remove (basisKet i)
    simpa [bell,takeF] using h
  · have h := quarter_create (basisKet i)
    simpa [bell] using h
lemma quarter_word (D : List (Oboe n)) : quant (quarter n)*word D=Complex.I^charge D • (word D*quant (quarter n)) := by
  induction D with
  | nil => simp [word,charge]
  | cons i D ih =>
    have e : charge (i::D)=(if i.1 then (1:ℤ) else -1)+charge D := by simp [charge]
    have d : word (i::D)=bell i*word D := by simp [word]
    rw [d,← mul_assoc,quarter_bell,Algebra.smul_mul_assoc,mul_assoc,ih,Algebra.mul_smul_comm,smul_smul,← mul_assoc,e,zpow_add₀ Complex.I_ne_zero]
/-- The one-particle operators commute with the rotation. -/
lemma quarter_dg (A : Op n) : Commute (quant (quarter n)) (dg A) := by
  have h (i j : n) : quant (quarter n)*(put i*takeF j)=(put i*takeF j)*quant (quarter n) := by
    have := quarter_word [(true,i),(false,j)]
    simpa [word,bell,charge] using this
  change _*_=_*_
  simp only [dg,dyad,Finset.mul_sum,Finset.sum_mul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,h]
lemma quarter_exp (A : Op n) : Commute (quant (quarter n)) (exp (dg A)) := (quarter_dg A).exp_right
lemma quarter_basis (s : Finset n) : acts (quant (quarter n)) (basisKet s)=Complex.I^s.card • basisKet s := by
  induction s using Finset.induction_on with
  | empty => rw [show basisKet (∅ : Finset n)=vacuum n from rfl,quant_vac]; simp
  | @insert i s e ih =>
    have h := quarter_word [(true,i)]
    have g : quant (quarter n)*put i=Complex.I • (put i*quant (quarter n)) := by simpa [word,bell,charge] using h
    rw [create_basis_is i s e,map_smul,← act_mul,g,act_smul,act_mul,ih,map_smul,Finset.card_insert_of_notMem e]
    simp only [smul_smul]; congr 1; ring
/-- A filled state over `P` rotates by `i ^ rank P`. -/
lemma Sea_quarter {P : Op n} {p : Wave n} (h : IsStarProjection P) (u : Sea P p) :
    acts (quant (quarter n)) p=Complex.I^P.rank • p := by
  obtain ⟨U,s,rfl⟩ := spot_projection P h
  have r : (twist U (cutM s)).rank=s.card := by
    have a := Index.Section.trace_rank h.isIdempotentElem
    rw [trace_twist,trace_cut] at a; exact_mod_cast a.symm
  rw [r]; nth_rw 1 [← u.1]; nth_rw 2 [← u.1]
  rw [act_twistLine,map_smul,smul_comm]; congr 1
  rw [← quant_column,← act_mul,← quant_mul,quarter_comm,quant_mul,act_mul,quarter_basis,map_smul]

lemma fourth (z : ℤ) : (1/4:ℂ)*∑ k∈range 4, (Complex.I^z)^k=if (4:ℤ) ∣ z then 1 else 0 := by
  have e : Complex.I^z=Complex.I^(z%4) := by
    nth_rw 1 [← Int.emod_add_mul_ediv z 4]
    rw [zpow_add₀ Complex.I_ne_zero,zpow_mul,show Complex.I^(4:ℤ)=1 by exact_mod_cast Complex.I_pow_four,one_zpow,mul_one]
  have a := Int.emod_nonneg z (show (4:ℤ)≠0 by norm_num)
  have b := Int.emod_lt_of_pos z (show (0:ℤ)<4 by norm_num)
  rw [e]; simp only [Int.dvd_iff_emod_eq_zero]
  generalize z%4=r at a b ⊢
  interval_cases r
  · norm_num [Finset.sum_range_succ]
  · simp [Finset.sum_range_succ,pow_succ]
  · have : Complex.I^(2:ℤ)=-1 := by exact_mod_cast Complex.I_sq
    rw [this]; norm_num [Finset.sum_range_succ]
  · have : Complex.I^(3:ℤ)=-Complex.I := by exact_mod_cast Complex.I_pow_three
    rw [this]; simp [Finset.sum_range_succ,pow_succ]
/-- Monomials whose charge is not a multiple of four do not contribute between two states
with the same rotation. -/
theorem keep_level {ι : Type*} (s : Finset ι) (φ : ι → ℂ) (D : ι → List (Oboe n)) {v w : Wave n} {c : ℂ} (hc : c≠0)
    (hv : acts (quant (quarter n)) v=c • v) (hw : acts (quant (quarter n)) w=c • w)
    (h : acts (∑ i∈s, φ i • word (D i)) v=w) : acts (∑ i∈s with Level (D i), φ i • word (D i)) v=w := by
  have p (k : ℕ) (i : ι) : acts (quant (quarter n)^k) (acts (word (D i)) v)=((Complex.I^charge (D i))^k*c^k) • acts (word (D i)) v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,act_mul,← act_mul _ (word _),quarter_word,act_smul,act_mul,hv,map_smul,map_smul,map_smul,ih]
      simp only [smul_smul]; congr 1; ring
  have q (k : ℕ) : acts (quant (quarter n)^k) w=c^k • w := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,act_mul,hw,map_smul,ih,smul_smul,pow_succ']
  have e (k : ℕ) : w=∑ i∈s, (φ i*(Complex.I^charge (D i))^k) • acts (word (D i)) v := by
    have a := congrArg (acts (quant (quarter n)^k)) h
    rw [q,act_sum,map_sum] at a
    simp only [act_smul,ContinuousLinearMap.smul_apply,map_smul,p,smul_smul] at a
    have b := congrArg ((c^k)⁻¹ • ·) a; simp only [smul_smul,inv_mul_cancel₀ (pow_ne_zero k hc),one_smul,Finset.smul_sum] at b
    rw [← b]; refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; field_simp
  have f : w=(1/4:ℂ) • ∑ k∈range 4, w := by rw [Finset.sum_const,card_range,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]; norm_num
  rw [f,Finset.sum_congr rfl fun k _ => e k,Finset.sum_comm,Finset.smul_sum,act_sum,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul,smul_smul,← Finset.mul_sum,mul_left_comm,fourth]
  unfold Level; split <;> simp [act_smul]
end YM.CF.Hake
