import NativeFlow432


/-! Factorize onsite exponentials into a left exponential and the adjoint on the right. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
theorem both_power (P Q X : Mat I) (m : ℕ) :
    (both P Q ^ m) X = both (P ^ m) (Q ^ m) X := by
  induction m with
  | zero => simp [both_apply]
  | succ m ih =>
    rw [pow_succ',pow_succ',pow_succ',mul_apply_eq_comp,ih,combine]

omit [Nonempty I] in
theorem Euler_pair (A B : Mat I) (n : ℕ) :
    corrected (both A 1 + both 1 B) (both A B) n =
      both (corrected A 0 n) (corrected B 0 n) := by
  ext1 X
  simp only [corrected,smul_zero,add_zero,completed_pair,add_apply,
    smul_apply,one_apply_eq_self]

theorem separate (A B X : Mat I) :
    exponential (both A 1 + both 1 B) X = both (exponential A) (exponential B) X := by
  let f : Map I →L[ℝ] Mat I := ContinuousLinearMap.apply ℝ (Mat I) X
  have hl := (f.continuous.tendsto _).comp
    (exponential_limit (both A 1 + both 1 B) (both A B))
  have hr := ((exponential_limit A 0).mul_const X).mul
    ((exponential_limit B 0).star)
  refine tendsto_nhds_unique (hl.congr' ?_) hr
  filter_upwards with n
  change (corrected (both A 1 + both 1 B) (both A B) n ^ n) X =
    both (corrected A 0 n ^ n) (corrected B 0 n ^ n) X
  rw [Euler_pair,both_power]

theorem paired_action (T : Mat I →L[ℂ] Mat I) (A : Mat I)
    (h : ∀ X, T X = A * X + X * Aᴴ) (r : ℝ) (X : Mat I) :
    exponential (r • T) X = both (exponential (r • A)) (exponential (r • A)) X := by
  rw [← separate]
  apply compare_exp
  intro Y
  simp only [add_apply,smul_apply,h,
    both_apply,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,star_trivial,
    mul_one,one_mul,mul_smul_comm,smul_mul_assoc,smul_add]

#print axioms TwistedVacuum.both_power
#print axioms TwistedVacuum.Euler_pair
#print axioms TwistedVacuum.separate
#print axioms TwistedVacuum.paired_action

end TwistedVacuum
end


/-! Anticommutation of the two-sided realization. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem first_car (p q : Bool) (i j : Q) :
    first p i * first q j + first q j * first p i =
      contraction (p,i) (q,j) • (1 : Super Q) := by
  ext1 X
  rw [add_apply,first_first,first_first,← add_mul]
  have e : act p i * act q j + act q j * act p i =
      contraction (p,i) (q,j) • (1 : Carrier Q) := act_car (p,i) (q,j)
  rw [e,smul_mul_assoc,one_mul,smul_apply,one_apply_eq_self]

theorem second_car (p q : Bool) (i j : Q) :
    secondSide p i * secondSide q j + secondSide q j * secondSide p i =
      contraction (p,i) (q,j) • (1 : Super Q) := by
  ext1 X
  have e : act p i * act q j + act q j * act p i =
      contraction (p,i) (q,j) • (1 : Carrier Q) := act_car (p,i) (q,j)
  rw [add_apply,second_second,second_second,
    mul_comm (holePhase q),← smul_add,← mul_add,add_comm,e,mul_smul_comm,mul_one,
    smul_apply,one_apply_eq_self]
  cases p <;> cases q <;> simp [holePhase,contraction]

theorem sides_letter (r : State Q) (p : Bool) (i : Bool × Q) :
    letter (twoSides r) (p,i) = sideAct p i := by cases p <;> rfl

theorem sides_car (r : State Q) (u v : Letter (Bool × Q)) :
    letter (twoSides r) u * letter (twoSides r) v +
      letter (twoSides r) v * letter (twoSides r) u = contraction u v • (1 : Super Q) := by
  rcases u with ⟨p,k,i⟩
  rcases v with ⟨q,l,j⟩
  rw [sides_letter,sides_letter]
  cases k <;> cases l
  · simpa [sideAct,contraction] using first_car p q i j
  · simp only [sideAct,Bool.false_eq_true,ite_false,ite_true,opposite_add]
    ext1 X
    rw [zero_apply,smul_apply]
    simp only [contraction,Prod.mk.injEq,Bool.false_eq_true,
      false_and,and_false,ite_false,zero_smul,Ne]
  · rw [add_comm]
    simp only [sideAct,Bool.false_eq_true,ite_false,ite_true,opposite_add]
    ext1 X
    rw [zero_apply,smul_apply]
    simp only [contraction,Prod.mk.injEq,Bool.true_eq_false,
      false_and,and_false,ite_false,zero_smul,Ne]
  · simpa [sideAct,contraction] using second_car p q i j

#print axioms TwistedVacuum.first_car
#print axioms TwistedVacuum.second_car
#print axioms TwistedVacuum.sides_letter
#print axioms TwistedVacuum.sides_car

end TwistedVacuum
end


/-! The corner matrix defines the correctly occupied bra and ket on the two sides. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
theorem vacuum_corner (r : State Q) : projectorAt r r r = 1 := by simp [projectorAt]

theorem killer_left (r : State Q) {p : Bool} {i : Q} (h : p = r i) :
    act p i * projectorAt r = 0 := by
  ext s t
  simp [Matrix.mul_apply,projectorAt,mul_ite,Finset.sum_ite_eq',act_right r h]

theorem killer_right (r : State Q) {p : Bool} {i : Q} (h : p ≠ r i) :
    projectorAt r * act p i = 0 := by
  ext s t
  by_cases e : s = r <;>
    simp [Matrix.mul_apply,projectorAt,e,ite_mul,Finset.sum_ite_eq',act_left r h]

theorem side_empty (r : State Q) (p : Bool) (j : Bool × Q) (h : p = splitOcc r j) :
    sideAct p j (projectorAt r) = 0 := by
  rcases j with ⟨b,i⟩
  cases b
  · change first p i _ = _
    rw [first_apply,Matrix.mul_assoc,killer_left r (show p = r i from h),mul_zero,smul_zero]
  · have e : p ≠ r i := by
      change p = (!r i) at h
      simp [h]
    change secondSide p i _ = _
    rw [second_apply,Matrix.mul_assoc,killer_right r e,mul_zero,smul_zero]

theorem side_bra (r : State Q) (p : Bool) (j : Bool × Q) (h : p ≠ splitOcc r j)
    (X : Carrier Q) : sideAct p j X r r = 0 := by
  rcases j with ⟨b,i⟩
  cases b
  · change first p i X r r = _
    rw [first_apply,Matrix.mul_assoc,Matrix.smul_apply,klein,Matrix.diagonal_mul]
    simp [Matrix.mul_apply,act_left r (show p ≠ r i from h)]
  · have e : p = r i := by
      change p ≠ (!r i) at h
      cases p <;> cases v : r i <;> simp_all
    change secondSide p i X r r = _
    rw [second_apply,Matrix.mul_assoc,Matrix.smul_apply,klein,Matrix.diagonal_mul]
    simp [Matrix.mul_apply,act_right r e]

#print axioms TwistedVacuum.vacuum_corner
#print axioms TwistedVacuum.killer_left
#print axioms TwistedVacuum.killer_right
#print axioms TwistedVacuum.side_empty
#print axioms TwistedVacuum.side_bra

end TwistedVacuum
end


/-! The product of two filled configurations realizes the physical vacuum on the two halves. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem two_filled (r : State Q) : Filled (twoSides r) (splitOcc r) := by
  constructor
  · exact vacuum_corner r
  · exact sides_car r
  · rintro ⟨p,j⟩ h T
    rw [sides_letter]
    exact side_bra r p j h (T (projectorAt r))
  · rintro ⟨p,j⟩ h T
    rw [sides_letter]
    change T (sideAct p j (projectorAt r)) r r = 0
    rw [side_empty r p j h,map_zero,Matrix.zero_apply]

omit [DecidableEq Q] in
theorem projector_star' (r : State Q) : (projectorAt r)ᴴ = projectorAt r := by
  ext i j
  simp only [Matrix.conjTranspose_apply,projectorAt]
  split_ifs <;> simp_all

theorem projector_square (r : State Q) : projectorAt r * projectorAt r = projectorAt r := by
  ext i j
  by_cases h : i = r <;>
    simp [Matrix.mul_apply,projectorAt,h,Finset.sum_ite_eq']

#print axioms TwistedVacuum.two_filled
#print axioms TwistedVacuum.projector_star'
#print axioms TwistedVacuum.projector_square

end TwistedVacuum
end


/-! Exponential of the initial operator applied to the filled-state projection. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def initialVector (r : State Q) (A : Carrier Q) := exponential A * projectorAt r

theorem initial_square (r : State Q) (A : Carrier Q) :
    both (exponential A) (exponential A) (projectorAt r) =
      initialVector r A * (initialVector r A)ᴴ := by
  rw [initialVector,Matrix.conjTranspose_mul,projector_star',both_apply,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (projectorAt _) (projectorAt _),projector_square]

theorem initial_heat (T : Super Q) (A : Carrier Q) (r : State Q)
    (h : ∀ X, T X = A * X + X * Aᴴ) :
    exponential T (projectorAt r) = initialVector r A * (initialVector r A)ᴴ := by
  have e := paired_action T A h 1 (projectorAt r)
  rw [one_smul,one_smul,initial_square] at e
  exact e

#print axioms TwistedVacuum.initialVector
#print axioms TwistedVacuum.initial_square
#print axioms TwistedVacuum.initial_heat

end TwistedVacuum
end