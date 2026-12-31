import Paper.FixedIndex
import Paper.Step24

/-! # Gaussian contacts with other insertions present

The first generator at each slot is the auxiliary gluino. A spectator
can depend on all physical gluinos and on auxiliary gluinos at other
sites. Its parity is arbitrary. -/

namespace Paper.Axial
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

section
variable {n : Type} [Fintype n] [DecidableEq n]

lemma pass_left (p : n) (Z : Grass n) :
    gen p * Z = subst (-1 : Matrix n n ℂ) Z * gen p := by
  rw [swap_involute,subst_comp,neg_mul_neg,Matrix.one_mul,subst_one]

lemma pass_pair (p q : n) (Z : Grass n) :
    (gen p * gen q) * Z = Z * (gen p * gen q) := by
  rw [mul_assoc,pass_left q,← mul_assoc,pass_left p,subst_comp,neg_mul_neg,
    Matrix.one_mul,subst_one,mul_assoc]

lemma absent_neg (p : n) {Z : Grass n} (e : deriv p Z = 0) :
    deriv p (subst (-1 : Matrix n n ℂ) Z) = 0 := by
  have h : (-1 : Matrix n n ℂ) = diagonal (fun _ => -1) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [h,deriv_diagonal,e,map_zero,smul_zero]

lemma right_generator (p : n) :
    subst second (gen p) = (gen (Sum.inr p) : Grass (n ⊕ n)) := by
  rw [subst_gen]; simp [second,Matrix.one_apply]

lemma absent_second (p : n) (Y : Grass n) :
    deriv (Sum.inl p) (subst second Y) = 0 := by
  induction Y using grass_induction with
  | one => rw [map_one,deriv_one]
  | add X Y x y => rw [map_add,map_add,x,y,add_zero]
  | smul c X x => rw [map_smul,map_smul,x,smul_zero]
  | mul X q x =>
    rw [map_mul,right_generator,deriv_gen,x]
    simp

lemma absent_mul (p : n) {Y Z : Grass n} (y : deriv p Y = 0) (z : deriv p Z = 0) :
    deriv p (Y * Z) = 0 := by rw [deriv_mul,y,z,mul_zero,zero_mul,zero_add]

lemma absent_right (p q : n) :
    deriv (Sum.inl p) (gen (Sum.inr q) : Grass (n ⊕ n)) = 0 := by
  rw [← right_generator]
  exact absent_second _ _

end

/-- The original two gluinos in the change of variables for the site average. -/
lemma shifted_generator (p : Component N) :
    subst shear (subst first (gluino p)) =
      gen (Sum.inl p) + gen (Sum.inr p) := by
  change subst shear (subst first (gen p)) = _
  rw [subst_comp,subst_gen]
  simp [shear,first,fromCols_mul_fromBlocks,Matrix.one_apply]

variable (L : Grass (Component N ⊕ Component N) →ₗ[ℂ] ℂ)
  (parts : ∀ Y q, L (Y * gen (Sum.inl q)) =
    ∑ r, onSpin chargeConj q r * L (deriv (Sum.inl r) Y))
  {x : Lattice N} {Y Z : Grass (Component N ⊕ Component N)}
  (y : ∀ r : Component N, r.1 = x → deriv (Sum.inl r) Y = 0)
  (z : ∀ r : Component N, r.1 = x → deriv (Sum.inl r) Z = 0)
include parts y z

/-- A single auxiliary factor at a site absent from both spectators integrates to zero. -/
theorem single_aux {p : Component N} (hp : p.1 = x) :
    L (Y * gen (Sum.inl p) * Z) = 0 := by
  rw [mul_assoc,pass_left,← mul_assoc,parts]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases e : r.1 = x
  · rw [absent_mul _ (y r e) (absent_neg _ (z r e)),map_zero,mul_zero]
  simp [onSpin,hp,Ne.symm e]

/-- Moving both generators through the right spectator gives no sign.
With the exponent of the auxiliary Gaussian the contraction is C q p. -/
theorem double_aux (p : Component N) (hp : p.1 = x) {q : Component N} (hq : q.1 = x) :
    L (Y * (gen (Sum.inl p) * gen (Sum.inl q)) * Z) =
      onSpin chargeConj q p * L (Y * Z) := by
  rw [mul_assoc,pass_pair,← mul_assoc,← mul_assoc,parts]
  rw [Finset.sum_eq_single p]
  · rw [deriv_gen,if_pos rfl,absent_mul _ (y p hp) (z p hp),zero_mul,sub_zero]
  · intro r _ h
    by_cases e : r.1 = x
    · rw [deriv_gen,if_neg (mt Sum.inl.inj h),absent_mul _ (y r e) (z r e),
        zero_mul,sub_zero,map_zero,mul_zero]
    simp [onSpin,hq,Ne.symm e]
  · simp

theorem insert_single {p : Component N} (hp : p.1 = x) :
    L (Y * subst shear (subst first (gluino p)) * Z) =
      L (Y * subst second (gluino p) * Z) := by
  rw [shifted_generator,mul_add,add_mul,map_add,single_aux L parts y z hp,zero_add]
  change _ = L (Y * subst second (gen p) * Z)
  rw [right_generator]

theorem insert_pair {p q : Component N} (hp : p.1 = x) (hq : q.1 = x) :
    L (Y * subst shear (subst first (gluino p * gluino q)) * Z) =
    L (Y * subst second (gluino p * gluino q) * Z) + onSpin chargeConj q p * L (Y*Z) := by
  have a := single_aux L parts (fun r e => absent_mul _ (y r e) (absent_right r p)) z hq
  have b := single_aux L parts y (fun r e => absent_mul _ (absent_right r q) (z r e)) hp
  rw [map_mul (subst (first (n:=Component N))),map_mul (subst (shear (N:=N))),
    shifted_generator,shifted_generator]
  simp only [add_mul,mul_add,map_add]
  rw [double_aux L parts y z p hp hq]
  simp only [mul_assoc] at a b ⊢
  change _ = L (Y * (subst second (gen p * gen q) * Z)) + _
  rw [map_mul (subst (second (n:=Component N))),right_generator,right_generator,a,b,zero_add,add_zero,add_comm,
    mul_assoc (gen (Sum.inr p))]

end
end Paper.Axial
