import YM.CF.Urn.Role
import YM.CF.Scree.Neutral
import YM.CF.Hake.Charge

/-! # Monomials whose charge is a multiple of four are invariant under fourth roots of unity -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Urn
open Finset Fock Scree Pastry Hake
open scoped Matrix.Norms.L2Operator BigOperators
attribute [local instance] opCStarAlgebra
variable {n : Type*} [LinearOrder n] [Fintype n]

/-- The phase of a creation operator is `c`, the phase of an annihilation operator is `c⁻¹`. -/
def turn (c : Rot) (b : Bool) : ℂ := if b then c.val else star (c.val:ℂ)
lemma turn_mul (c : Rot) (b : Bool) : turn c b*turn c (!b)=1 := by
  have h := Unitary.mem_iff.mp c.val.property
  cases b <;> simp only [turn,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false]
  exacts [h.1,h.2]
lemma turn_ne (c : Rot) (b : Bool) : turn c b≠0 := left_ne_zero_of_mul_eq_one (turn_mul c b)
lemma turn_zpow (c : Rot) (b : Bool) : turn c b=turn c true^(if b then (1:ℤ) else -1) := by
  cases b
  · simp only [Bool.false_eq_true,if_false,zpow_neg_one]; exact eq_inv_of_mul_eq_one_right (turn_mul c true)
  · simp

lemma phase_apply (c : Rot) (i j : n) : (Scree.phaseU n c).val i j=if i=j then (c.val:ℂ) else 0 := by
  change ((c.val:ℂ) • (1:Op n)) i j=_
  rw [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
/-- The matrix of the rotation in the basis of creation and annihilation operators. -/
lemma sewV_phase (c : Rot) (i j : LeanV n) : sewV (phaseU n c) false i j=if j=i then turn c i.1 else 0 := by
  rcases i with ⟨b,i⟩; rcases j with ⟨a,j⟩
  unfold sewV; rw [cream]
  cases a <;> cases b <;> simp [crib,thread,ccU,phase_apply,turn,Prod.ext_iff,cc]
  split <;> simp
lemma turn_bell (c : Rot) (i : Hake.Oboe n) : lotB false false (phaseU n c) (Hake.bell i)=turn c i.1 • Hake.bell i := by
  rw [mole]; unfold roseB; simp only [sewV_phase,ite_smul,zero_smul]
  exact (Finset.sum_ite_eq' univ i _).trans (if_pos (mem_univ _))
lemma turn_put (c : Rot) (i : LeanV n) : lotY false false (phaseU n c) (put i)=turn c i.1 • put i := by
  rw [mold]; unfold roseB; simp only [sewV_phase,ite_smul,zero_smul]
  exact (Finset.sum_ite_eq' univ i _).trans (if_pos (mem_univ _))

/-- `A` is invariant under the rotation of the fermions by every fourth root of unity. -/
def Still (A : FC n) : Prop := ∀ c : Rot, lotB false false (phaseU n c) A=A
lemma turn_smul (c : Rot) (A : FC n) (z : ℂ) : lotB false false (phaseU n c) (z • A)=z • lotB false false (phaseU n c) A :=
  visage false false _ A z
namespace Still
variable {A B : FC n}
lemma zero : Still (0 : FC n) := fun _ => map_zero _
lemma one : Still (1 : FC n) := fun _ => map_one _
lemma add (h : Still A) (g : Still B) : Still (A+B) := fun c => by rw [map_add,h c,g c]
lemma mul (h : Still A) (g : Still B) : Still (A*B) := fun c => by rw [map_mul,h c,g c]
lemma smul (h : Still A) (z : ℂ) : Still (z • A) := fun c => by rw [turn_smul,h c]
lemma sum {ι : Type*} (s : Finset ι) {f : ι → FC n} (h : ∀ i∈s, Still (f i)) : Still (∑ i∈s, f i) :=
  fun c => by rw [map_sum]; exact Finset.sum_congr rfl fun i hi => h i hi c
end Still

/-- A property that holds for monomials and is stable under linear combinations holds for every operator. -/
lemma every {p : FC n → Prop} (z : p 0) (a : ∀ x y, p x → p y → p (x+y)) (s : ∀ (c : ℂ) x, p x → p (c • x))
    (w : ∀ D : List (Hake.Oboe n), p (D.map Hake.bell).prod) (A : FC n) : p A := by
  have sum {ι : Type _} (t : Finset ι) (f : ι → FC n) (h : ∀ i, p (f i)) : p (∑ i∈t, f i) := by
    classical
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact z
    | insert i t e ih => rw [Finset.sum_insert e]; exact a _ _ (h i) ih
  have e : A=Hake.pour ((hope n).symm A) := by
    conv_lhs => rw [← (hope n).apply_symm_apply A]
    let H := (hope n).symm A; change wont orchestra H=_; simp [wont,playB,Hake.pour,H]
  rw [e]; unfold Hake.pour
  exact sum _ _ fun i => by
    obtain ⟨D,h⟩ := duet (n:=n) i
    exact s _ _ (h ▸ w D)

lemma turn_word (c : Rot) (D : List (Hake.Oboe n)) :
    lotB false false (phaseU n c) (D.map Hake.bell).prod=turn c true^Hake.charge D • (D.map Hake.bell).prod := by
  induction D with
  | nil => rw [List.map_nil,List.prod_nil,map_one]; simp [Hake.charge]
  | cons i D ih =>
    have e : Hake.charge (i::D)=(if i.1 then (1:ℤ) else -1)+Hake.charge D := by simp [Hake.charge]
    rw [List.map_cons,List.prod_cons,map_mul,turn_bell,ih,smul_mul_smul_comm,e,zpow_add₀ (turn_ne c true),← turn_zpow]
/-- A monomial whose charge is a multiple of four is invariant. -/
theorem still_word {D : List (Hake.Oboe n)} (h : Hake.Level D) : Still (D.map Hake.bell).prod := fun c => by
  obtain ⟨k,h⟩ := h
  have e : turn c true^(4:ℤ)=1 := by rw [turn,if_pos rfl]; exact_mod_cast c.property
  rw [turn_word,h,zpow_mul,e,one_zpow,one_smul]

/-- The inverse of the rotation. -/
def back (c : Rot) : Rot := ⟨star c.val,by
  have h := c.property
  change (star (c.val:ℂ))^4=1; rw [← star_pow,h,star_one]⟩
lemma turn_back (c : Rot) (b : Bool) : turn (back c) b=star (turn c b) := by
  cases b
  · change star (star (c.val:ℂ))=star (star (c.val:ℂ)); rfl
  · rfl
lemma turn_not (c : Rot) (b : Bool) : turn c (!b)=star (turn c b) := by
  cases b
  · change (c.val:ℂ)=star (star (c.val:ℂ)); rw [star_star]
  · rfl
/-- The rotation that a map with conjugation flag `b` turns into `c`. -/
def carry (b : Bool) (c : Rot) : Rot := if b then back c else c
lemma turn_carry (c : Rot) (b r x : Bool) : turn c (x.xor r)=Scroll.cSignX (b.xor r) (turn (carry b c) x) := by
  have h : ((back c).val:ℂ)=star (c.val:ℂ) := rfl
  cases b <;> cases r <;> cases x <;> simp [carry,Scroll.cSignX,h,turn]
lemma turn_lot_bell (c : Rot) (b r : Bool) (U : UNI n) (i : Hake.Oboe n) :
    lotB false false (phaseU n c) (lotB b r U (Hake.bell i))=lotB b r U (lotB false false (phaseU n (carry b c)) (Hake.bell i)) := by
  rw [turn_bell (carry b c) i,visage,mole]; unfold roseB
  rw [map_sum,Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [turn_smul,turn_bell,smul_comm]
  by_cases h : j.1=i.1.xor r
  · rw [h,turn_carry c b r i.1]
  · have : sewV U r i j=0 := by
      rcases i with ⟨x,i⟩; rcases j with ⟨y,j⟩
      unfold sewV; rw [cream,if_neg h]
    rw [this,zero_smul,smul_zero,smul_zero]
lemma turn_lot_word (c : Rot) (b r : Bool) (U : UNI n) (D : List (Hake.Oboe n)) :
    lotB false false (phaseU n c) (lotB b r U (D.map Hake.bell).prod)=lotB b r U (lotB false false (phaseU n (carry b c)) (D.map Hake.bell).prod) := by
  have h : ((lotB false false (phaseU n c)).comp (lotB b r U)) (D.map Hake.bell).prod
      =((lotB b r U).comp (lotB false false (phaseU n (carry b c)))) (D.map Hake.bell).prod := by
    rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => turn_lot_bell c b r U i)
  exact h
/-- A gauge, lattice or reflection map carries the rotation to the rotation or to its inverse. -/
lemma turn_lot (c : Rot) (b r : Bool) (U : UNI n) (A : FC n) :
    lotB false false (phaseU n c) (lotB b r U A)=lotB b r U (lotB false false (phaseU n (carry b c)) A) := by
  induction A using every with
  | z => simp only [map_zero]
  | a x y h g => rw [map_add (lotB b r U),map_add (lotB false false (phaseU n c)),h,g,← map_add (lotB b r U),← map_add]
  | s z x h => rw [visage,turn_smul,h,turn_smul,visage]
  | w D => exact turn_lot_word c b r U D
lemma Still.lot {A : FC n} (h : Still A) (b r : Bool) (U : UNI n) : Still (lotB b r U A) := fun c =>
  (turn_lot c b r U A).trans (congrArg (lotB b r U) (h _))
end YM.CF.Urn
end
