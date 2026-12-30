import YM.CF.Index.Compare

/-! # The rank of the overlap projector is additive over subrepresentations -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Index.Section
open Lattice Lat SU Filter
open scoped Matrix.Norms.L2Operator MatrixOrder Topology BigOperators Kronecker Matrix
attribute [local instance] opCStarAlgebra

section Abstract
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
/-- `J` carries `B` to `A`. -/
def Carry (J : Matrix n k ℂ) (A : Op n) (B : Op k) := A*J=J*B
namespace Carry
variable {J : Matrix n k ℂ} {A C : Op n} {B D : Op k}
lemma one : Carry J 1 1 := by unfold Carry; rw [Matrix.one_mul,Matrix.mul_one]
lemma add (h : Carry J A B) (g : Carry J C D) : Carry J (A+C) (B+D) := by
  unfold Carry at *; rw [Matrix.add_mul,Matrix.mul_add,h,g]
lemma neg (h : Carry J A B) : Carry J (-A) (-B) := by unfold Carry at *; rw [Matrix.neg_mul,Matrix.mul_neg,h]
lemma sub (h : Carry J A B) (g : Carry J C D) : Carry J (A-C) (B-D) := by rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add g.neg
lemma mul (h : Carry J A B) (g : Carry J C D) : Carry J (A*C) (B*D) := by
  unfold Carry at *; rw [Matrix.mul_assoc,g,← Matrix.mul_assoc,h,Matrix.mul_assoc]
lemma smul (r : ℝ) (h : Carry J A B) : Carry J (r • A) (r • B) := by
  unfold Carry at *; rw [Matrix.smul_mul,Matrix.mul_smul,h]
lemma pow (h : Carry J A B) (i : ℕ) : Carry J (A^i) (B^i) := by
  induction i with
  | zero => simpa using one
  | succ i ih => rw [pow_succ,pow_succ]; exact ih.mul h
lemma sum {I : Type*} (s : Finset I) {X : I → Op n} {Y : I → Op k} (h : ∀ i, Carry J (X i) (Y i)) : Carry J (∑ i∈s, X i) (∑ i∈s, Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Carry]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih
lemma approx (h : Carry J A B) (i : ℕ) : Carry J (approxP A i) (approxP B i) :=
  (one.add ((h.smul _).mul (sum _ fun j => ((one.sub ((h.pow 2).smul _)).pow j).smul _))).smul _
end Carry
lemma approx_tends [Nonempty n] {A : Op n} (h : Safe A) : Tendsto (approxP A) atTop (𝓝 (projector A)) := by
  have e := ((tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt).mul_const (1-rho)⁻¹).const_mul (‖A‖/32)
  rw [zero_mul,mul_zero] at e
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) e)
  rw [norm_sub_rev]; exact projector_tail i h.good rho_lt
lemma Carry.projector [Nonempty n] [Nonempty k] {J : Matrix n k ℂ} {A : Op n} {B : Op k} (h : Carry J A B) (hA : Safe A) (hB : Safe B) :
    Carry J (projector A) (projector B) := by
  have l : Tendsto (fun i => approxP A i*J) atTop (𝓝 (YM.CF.projector A*J)) :=
    ((continuous_id.matrix_mul continuous_const).tendsto _).comp (approx_tends hA)
  have r : Tendsto (fun i => J*approxP B i) atTop (𝓝 (J*YM.CF.projector B)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto _).comp (approx_tends hB)
  exact tendsto_nhds_unique l (r.congr fun i => (h.approx i).symm)

/-- The trace of a projection is its rank. -/
lemma trace_rank {P : Op n} (h : IsIdempotentElem P) : P.trace=(P.rank:ℂ) := by
  have e : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P*Matrix.toLin' P=_
    rw [Module.End.mul_eq_comp,← Matrix.toLin'_mul,h.eq]
  have t := (LinearMap.IsIdempotentElem.isProj_range _ e).trace
  rw [Matrix.trace_toLin'_eq] at t
  rw [t]; rfl

/-- `J` on every site and spin component. -/
def spread (N : Side) (J : Matrix n k ℂ) : Matrix (Tx N n) (Tx N k) ℂ :=
  Matrix.of fun x y => if x.1=y.1 then ((1:Op SpinIdx) ⊗ₖ J) x.2 y.2 else 0
lemma jump_spread {N : Side} (f : Equiv.Perm (Site N)) (A : Site N → Op (SpinIdx×n)) (J : Matrix n k ℂ) :
    jump f A*spread N J=Matrix.of fun x y => if f x.1=y.1 then (A x.1*((1:Op SpinIdx) ⊗ₖ J)) x.2 y.2 else 0 := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [Matrix.mul_apply,jump_apply,spread,Matrix.of_apply]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (f x)]
  · by_cases h : f x=y <;> simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  simp
lemma spread_jump {N : Side} (f : Equiv.Perm (Site N)) (A : Site N → Op (SpinIdx×k)) (J : Matrix n k ℂ) :
    spread N J*jump f A=Matrix.of fun x y => if f x.1=y.1 then (((1:Op SpinIdx) ⊗ₖ J)*A x.1) x.2 y.2 else 0 := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [Matrix.mul_apply,jump_apply,spread,Matrix.of_apply]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single x]
  · by_cases h : f x=y <;> simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  simp
lemma carry_jump {N : Side} (f : Equiv.Perm (Site N)) {A : Site N → Op (SpinIdx×n)} {B : Site N → Op (SpinIdx×k)} {J : Matrix n k ℂ}
    (h : ∀ x, A x*((1:Op SpinIdx) ⊗ₖ J)=((1:Op SpinIdx) ⊗ₖ J)*B x) : Carry (spread N J) (jump f A) (jump f B) := by
  unfold Carry; rw [jump_spread,spread_jump]; simp only [h]
end Abstract
section Reps
variable {n k : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype k] [DecidableEq k] [Nonempty k]
variable (R : E →* UNI n) (T : E →* UNI k) (J : Matrix n k ℂ) (h : ∀ g, (R g).val*J=J*(T g).val)
include h
lemma carry_color (g : E) : color R g*((1:Op SpinIdx) ⊗ₖ J)=((1:Op SpinIdx) ⊗ₖ J)*color T g := by
  unfold color; rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,h]
lemma carry_shift {N : Side} (cut : Site N) (U : Bkg N) (i : Axis) : Carry (spread N J) (shift R U cut i) (shift T U cut i) :=
  carry_jump _ fun x => by unfold hop; rw [Matrix.smul_mul,Matrix.mul_smul,carry_color R T J h]
lemma carry_back {N : Side} (cut : Site N) (U : Bkg N) (i : Axis) : Carry (spread N J) (star (shift R U cut i)) (star (shift T U cut i)) := by
  unfold shift; rw [jump_star,jump_star]
  refine carry_jump _ fun x => ?_
  unfold hop; rw [star_smul,star_smul,← color_inv,← color_inv,Matrix.smul_mul,Matrix.mul_smul,carry_color R T J h]
omit h in
lemma carry_spin {N : Side} (A : Op SpinIdx) : Carry (spread N J) (spin N n A) (spin N k A) :=
  carry_jump _ fun x => by rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]
lemma carry_frame {N : Side} (cut : Site N) (U : Bkg N) : Carry (spread N J) (frame R U cut).H (frame T U cut).H := by
  have hi (i) : Carry (spread N J) ((frame R U cut).inc i) ((frame T U cut).inc i) :=
    (Carry.one.sub (((carry_shift R T J h cut U i).add (carry_back R T J h cut U i)).smul _)).add
      ((carry_spin J _).mul (((carry_shift R T J h cut U i).sub (carry_back R T J h cut U i)).smul _))
  exact (carry_spin J _).mul (Carry.one.neg.add (Carry.sum _ hi))

omit h [Fintype n] [Nonempty n] [Nonempty k] in
lemma spread_star (N : Side) : (spread N J)ᴴ=spread N Jᴴ := by
  ext ⟨x,s,i⟩ ⟨y,t,j⟩
  by_cases e : y=x
  · subst e; by_cases f : t=s
    · subst f; simp [spread]
    simp [spread,f,Ne.symm f]
  simp [spread,e,Ne.symm e]
omit h [Nonempty n] [Nonempty k] in
lemma spread_mul (N : Side) {m : Type} [Fintype m] [DecidableEq m] (L : Matrix k m ℂ) : spread N J*spread N L=spread N (J*L) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [Matrix.mul_apply]; simp only [spread,Matrix.of_apply]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single x]
  · by_cases e : x=y
    · subst e; simp only [if_true]; rw [← Matrix.mul_apply,← Matrix.mul_kronecker_mul,Matrix.one_mul]
    simp [e]
  · intro b _ hb; simp [Ne.symm hb]
  simp
omit h [Nonempty n] [Fintype k] [Nonempty k] [DecidableEq k] in
lemma spread_one (N : Side) : spread N (1 : Op n)=1 := by
  ext ⟨x,i⟩ ⟨y,j⟩; unfold spread; rw [Matrix.one_kronecker_one]; by_cases e : x=y <;> simp [e,Matrix.one_apply]
omit h [Nonempty n] [Fintype n] [Fintype k] [Nonempty k] [DecidableEq k] [DecidableEq n] in
lemma spread_add (N : Side) (L : Matrix n k ℂ) : spread N (J+L)=spread N J+spread N L := by
  ext ⟨x,i⟩ ⟨y,j⟩; by_cases e : x=y <;> simp [spread,e,mul_add]
/-- The part of the index carried by an isometric subrepresentation. -/
lemma trace_part {N : Side} (cut : Site N) (U : Bkg N) (hJ : Jᴴ*J=1) (hR : PlaqBound R U (1/60)) (hT : PlaqBound T U (1/60)) :
    (projector (frame R U cut).H*spread N (J*Jᴴ)).trace=((projector (frame T U cut).H).rank:ℂ) := by
  have c := (carry_frame R T J h cut U).projector (band R U cut hR) (band T U cut hT)
  unfold Carry at c
  rw [← spread_mul,← Matrix.mul_assoc,c,Matrix.trace_mul_comm,← Matrix.mul_assoc,← spread_star,spread_star,spread_mul,hJ,spread_one,Matrix.one_mul]
  exact trace_rank (band T U cut hT).projection.isIdempotentElem
end Reps
end YM.CF.Index.Section
