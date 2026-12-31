import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! Source-derived native finite CAR port. See ORIGINAL_SHA256SUMS and
PORT_DIFF.md, scope limited to the exact finite operator declarations
used by the varying-midpoint extension. -/
/-! Matrix kernels on the two halves and their real diagonal readings. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {I Z : Type} [Fintype I]


abbrev Mat (I : Type) := Matrix I I ℂ

abbrev Map (I : Type) [Fintype I] := Mat I →L[ℝ] Mat I

def both (U V : Mat I) : Map I :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => U * X * Vᴴ
    map_add' := fun _ _ => by simp only [Matrix.mul_add,Matrix.add_mul]
    map_smul' := fun c X => by
      simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul]
  }

theorem both_apply (U V X : Mat I) : both U V X = U * X * Vᴴ := rfl

theorem combine (U V R S X : Mat I) :
    both R S (both U V X) = both (R * U) (S * V) X := by
  simp only [both_apply,Matrix.conjTranspose_mul,Matrix.mul_assoc]


end TwistedVacuum
end


/-! An arbitrary realization of the finite CAR with a prescribed filled state. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q A : Type} [NormedRing A] [NormedAlgebra ℂ A]

structure Fermions (Q A : Type) [NormedRing A] [NormedAlgebra ℂ A] where
  creation : Q → A
  removal : Q → A
  vacuum : A →L[ℂ] ℂ

abbrev Letter (Q : Type) := Bool × Q

def letter (F : Fermions Q A) (u : Letter Q) :=
  if u.1 then F.creation u.2 else F.removal u.2

def word (F : Fermions Q A) (w : List (Letter Q)) := (w.map (letter F)).prod

theorem word_cons (F : Fermions Q A) (u : Letter Q) (w : List (Letter Q)) :
    word F (u :: w) = letter F u * word F w := rfl

theorem word_append (F : Fermions Q A) (u v : List (Letter Q)) :
    word F (u ++ v) = word F u * word F v := by simp [word]

def contraction [DecidableEq Q] (u v : Letter Q) : ℂ :=
  if u.1 ≠ v.1 ∧ u.2 = v.2 then 1 else 0

structure Filled [DecidableEq Q] (F : Fermions Q A) (occ : Q → Bool) : Prop where
  normalized : F.vacuum 1 = 1
  car : ∀ u v, letter F u * letter F v + letter F v * letter F u = contraction u v • (1:A)
  left : ∀ u : Letter Q, u.1 ≠ occ u.2 → ∀ X, F.vacuum (letter F u * X) = 0
  right : ∀ u : Letter Q, u.1 = occ u.2 → ∀ X, F.vacuum (X * letter F u) = 0

theorem move_one [DecidableEq Q] {F : Fermions Q A} {occ : Q → Bool}
    (h : Filled F occ) (u v : Letter Q) (X Y : A) :
    F.vacuum (X * letter F u * (letter F v * Y)) =
      contraction u v * F.vacuum (X * Y) -
        F.vacuum (X * letter F v * (letter F u * Y)) := by
  apply eq_sub_of_add_eq
  rw [← map_add,mul_assoc,mul_assoc X (letter F v),← mul_add,
    ← mul_assoc (letter F u),← mul_assoc (letter F v),← add_mul,h.car,
    smul_mul_assoc,one_mul,mul_smul_comm,map_smul,smul_eq_mul]

#print axioms TwistedVacuum.Fermions
#print axioms TwistedVacuum.Letter
#print axioms TwistedVacuum.letter
#print axioms TwistedVacuum.word
#print axioms TwistedVacuum.word_cons
#print axioms TwistedVacuum.word_append
#print axioms TwistedVacuum.contraction
#print axioms TwistedVacuum.Filled
#print axioms TwistedVacuum.move_one

end TwistedVacuum
end


noncomputable section
namespace TwistedVacuum
variable {Q A : Type} [NormedRing A] [NormedAlgebra ℂ A]
open scoped BigOperators
def quantize [Fintype Q] (F : Fermions Q A) (M : Matrix Q Q ℂ) : A :=
  ∑ i, ∑ j, M i j • (F.creation i * F.removal j)

end TwistedVacuum
end


/-! Finite occupation strings and single changes of occupation. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

abbrev State (Q : Type) := Q → Bool

def toggle (i : Q) (r : State Q) : State Q := Function.update r i (!(r i))

omit [Fintype Q] in
theorem toggle_same (i : Q) (r : State Q) : toggle i r i = !(r i) := by
  simp [toggle]

omit [Fintype Q] in
theorem toggle_other {i j : Q} (h : j ≠ i) (r : State Q) : toggle i r j = r j := by
  simp [toggle,h]

omit [Fintype Q] in
theorem toggle_twice (i : Q) (r : State Q) : toggle i (toggle i r) = r := by
  funext j
  by_cases h : j = i
  · subst j
    rw [toggle_same,toggle_same,Bool.not_not]
  · rw [toggle_other h,toggle_other h]

omit [Fintype Q] in
theorem toggle_commute {i j : Q} (h : i ≠ j) (r : State Q) :
    toggle i (toggle j r) = toggle j (toggle i r) := by
  funext k
  by_cases h₁ : k = i
  · subst k
    rw [toggle_same,toggle_other h,toggle_other h,toggle_same]
  by_cases h₂ : k = j
  · subst k
    rw [toggle_other h.symm,toggle_same,toggle_same,toggle_other h.symm]
  rw [toggle_other h₁,toggle_other h₂,toggle_other h₂,toggle_other h₁]

def label (i : Q) : ℕ := (Fintype.equivFin Q i).val

omit [DecidableEq Q] in
theorem label_inj {i j : Q} (h : label i = label j) : i = j :=
  (Fintype.equivFin Q).injective (Fin.ext h)

def signBit (b : Bool) : ℂ := if b then -1 else 1

theorem sign_flip (b : Bool) : signBit (!b) = -signBit b := by cases b <;> simp [signBit]

theorem sign_inv (b : Bool) : signBit b * signBit b = 1 := by cases b <;> simp [signBit]

def factors (i : Q) (r : State Q) (j : Q) : ℂ :=
  if label j < label i then signBit (r j) else 1

def stringSign (i : Q) (r : State Q) := ∏ j, factors i r j

#print axioms TwistedVacuum.State
#print axioms TwistedVacuum.toggle
#print axioms TwistedVacuum.toggle_same
#print axioms TwistedVacuum.toggle_other
#print axioms TwistedVacuum.toggle_twice
#print axioms TwistedVacuum.toggle_commute
#print axioms TwistedVacuum.label
#print axioms TwistedVacuum.label_inj
#print axioms TwistedVacuum.signBit
#print axioms TwistedVacuum.sign_flip
#print axioms TwistedVacuum.sign_inv
#print axioms TwistedVacuum.factors
#print axioms TwistedVacuum.stringSign

end TwistedVacuum
end

/-! Changing one bit changes exactly one sign in the earlier Jordan-Wigner string. -/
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
theorem string_unit (i : Q) (r : State Q) : stringSign i r * stringSign i r = 1 := by
  rw [stringSign,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  unfold factors
  split <;> simp [sign_inv]

omit [DecidableEq Q] in
theorem string_real (i : Q) (r : State Q) : star (stringSign i r) = stringSign i r := by
  simp only [stringSign,star_prod]
  refine Finset.prod_congr rfl ?_
  intro j _
  unfold factors signBit
  split_ifs <;> simp

theorem toggle_string (i j : Q) (r : State Q) :
    stringSign i (toggle j r) = if label j < label i then -stringSign i r else stringSign i r := by
  unfold stringSign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (factors i r) (Finset.mem_univ j)]
  have eq : (∏ k ∈ Finset.univ.erase j, factors i (toggle j r) k) =
      ∏ k ∈ Finset.univ.erase j, factors i r k := by
    refine Finset.prod_congr rfl ?_
    intro k hk
    rw [factors,factors,toggle_other (Finset.mem_erase.mp hk).1]
  rw [eq,factors,factors,toggle_same,sign_flip]
  split <;> simp

theorem no_change (i : Q) (r : State Q) : stringSign i (toggle i r) = stringSign i r := by
  simp [toggle_string]

theorem exchange_sign {i j : Q} (h : i ≠ j) (r : State Q) :
    stringSign i r * stringSign j (toggle i r) =
      -(stringSign j r * stringSign i (toggle j r)) := by
  have e : label i ≠ label j := fun s => h (label_inj s)
  rcases lt_or_gt_of_ne e with a|a <;>
    simp [toggle_string,a,not_lt.mpr a.le,mul_comm]

#print axioms TwistedVacuum.string_unit
#print axioms TwistedVacuum.string_real
#print axioms TwistedVacuum.toggle_string
#print axioms TwistedVacuum.no_change
#print axioms TwistedVacuum.exchange_sign

end TwistedVacuum
end

/-! Explicit raising and lowering matrices, with their complete anticommutation identities. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def act (b : Bool) (i : Q) : Mat (State Q) :=
  fun r s => if r i = b then (if s = toggle i r then stringSign i r else 0) else 0

theorem act_mul (p : Bool) (i : Q) (M : Mat (State Q)) (r s : State Q) :
    (act p i * M) r s = if r i = p then stringSign i r * M (toggle i r) s else 0 := by
  by_cases h : r i = p <;>
    simp [act,Matrix.mul_apply,h,ite_mul,Finset.sum_ite_eq',zero_mul]

theorem act_same (p q : Bool) (i : Q) :
    act p i * act q i + act q i * act p i = if p ≠ q then 1 else 0 := by
  ext r s
  rw [Matrix.add_apply,act_mul,act_mul]
  cases p <;> cases q <;> cases h : r i <;>
    simp [act,toggle_twice,toggle_same,no_change,h,Matrix.one_apply,eq_comm,
      mul_ite,string_unit]

theorem act_other (p q : Bool) {i j : Q} (h : i ≠ j) :
    act p i * act q j + act q j * act p i = 0 := by
  ext r s
  rw [Matrix.add_apply,act_mul,act_mul]
  simp only [act,toggle_other h,toggle_other h.symm,toggle_commute h,
    Matrix.zero_apply]
  split_ifs <;> simp [exchange_sign h]

theorem act_star (p : Bool) (i : Q) : (act p i)ᴴ = act (!p) i := by
  ext r s
  have e : r = toggle i s ↔ s = toggle i r := by
    constructor <;> rintro rfl <;> rw [toggle_twice]
  rw [Matrix.conjTranspose_apply]
  by_cases h : s = toggle i r
  · subst s
    cases p <;> cases hr : r i <;>
      simp [act,toggle_twice,toggle_same,hr,no_change,string_real]
  · simp [act,mt e.mp h,h]

def bitFermions (r : State Q) : Fermions Q (Mat (State Q)) where
  creation := act true
  removal := act false
  vacuum := LinearMap.toContinuousLinearMap {
    toFun M := M r r
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

#print axioms TwistedVacuum.act
#print axioms TwistedVacuum.act_mul
#print axioms TwistedVacuum.act_same
#print axioms TwistedVacuum.act_other
#print axioms TwistedVacuum.act_star
#print axioms TwistedVacuum.bitFermions

end TwistedVacuum
end

/-! The explicit finite Fock matrices satisfy the filled-state laws for any occupation. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem bit_letter (r : State Q) (p : Bool) (i : Q) :
    letter (bitFermions r) (p,i) = act p i := by cases p <;> rfl

theorem act_car (u v : Letter Q) : act u.1 u.2 * act v.1 v.2 +
    act v.1 v.2 * act u.1 u.2 = contraction u v • (1 : Mat (State Q)) := by
  rcases u with ⟨p,i⟩
  rcases v with ⟨q,j⟩
  by_cases h : i = j
  · subst j
    by_cases e : p = q <;> simp [act_same,contraction,e]
  · simp only [act_other p q h,contraction,h,and_false,ite_false,zero_smul]

theorem act_left (r : State Q) {p : Bool} {i : Q} (h : p ≠ r i) (s : State Q) :
    act p i r s = 0 := by simp [act,h.symm]

theorem act_right (r : State Q) {p : Bool} {i : Q} (h : p = r i) (s : State Q) :
    act p i s r = 0 := by
  apply star_eq_zero.mp
  change (act p i)ᴴ r s = 0
  rw [act_star]
  apply act_left
  simp [h]

theorem bit_filled (r : State Q) : Filled (bitFermions r) r := by
  constructor
  · exact Matrix.one_apply_eq r
  · rintro ⟨p,i⟩ ⟨q,j⟩
    rw [bit_letter,bit_letter]
    exact act_car (p,i) (q,j)
  · rintro ⟨p,i⟩ h M
    rw [bit_letter]
    change (act p i * M) r r = _
    simp [Matrix.mul_apply,act_left r (show p ≠ r i from h)]
  · rintro ⟨p,i⟩ h M
    rw [bit_letter]
    change (M * act p i) r r = _
    simp [Matrix.mul_apply,act_right r (show p = r i from h)]

#print axioms TwistedVacuum.bit_letter
#print axioms TwistedVacuum.act_car
#print axioms TwistedVacuum.act_left
#print axioms TwistedVacuum.act_right
#print axioms TwistedVacuum.bit_filled

end TwistedVacuum
end

/-! Parity supplies the sign between the two copies of the fermion algebra. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def totalSign (r : State Q) : ℂ := ∏ i, signBit (r i)

def klein (Q : Type) [Fintype Q] [DecidableEq Q] : Mat (State Q) := Matrix.diagonal totalSign

omit [DecidableEq Q] in
theorem total_unit (r : State Q) : totalSign r * totalSign r = 1 := by
  rw [totalSign,← Finset.prod_mul_distrib]
  simp [sign_inv]

theorem total_flip (i : Q) (r : State Q) : totalSign (toggle i r) = -totalSign r := by
  unfold totalSign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => signBit (r j)) (Finset.mem_univ i),
    toggle_same,sign_flip,neg_mul]
  congr 2
  refine Finset.prod_congr rfl ?_
  intro j hj
  rw [toggle_other (Finset.mem_erase.mp hj).1]

theorem klein_unit : klein Q * klein Q = 1 := by
  ext r s
  by_cases h : r = s <;>
    simp [klein,h,Matrix.one_apply,total_unit]

theorem klein_odd (p : Bool) (i : Q) : klein Q * act p i = -(act p i * klein Q) := by
  ext r s
  simp only [klein,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.neg_apply,act]
  by_cases h : s = toggle i r
  · subst s
    simp [total_flip,mul_comm]
  · simp [h]

#print axioms TwistedVacuum.totalSign
#print axioms TwistedVacuum.klein
#print axioms TwistedVacuum.total_unit
#print axioms TwistedVacuum.total_flip
#print axioms TwistedVacuum.klein_unit
#print axioms TwistedVacuum.klein_odd

end TwistedVacuum
end

/-! A representation by complex-linear maps on the matrix of two occupation strings. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

abbrev Carrier (Q : Type) := Mat (State Q)
abbrev Super (Q : Type) [Fintype Q] [DecidableEq Q] := Carrier Q →L[ℂ] Carrier Q

def first (p : Bool) (i : Q) : Super Q :=
  LinearMap.toContinuousLinearMap {
    toFun X := (-Complex.I) • (klein Q * act p i * X)
    map_add' _ _ := by simp only [mul_add,smul_add]
    map_smul' z X := by rw [mul_smul_comm,smul_comm]; rfl
  }

def holePhase (p : Bool) : ℂ := if p then -Complex.I else Complex.I

def secondSide (p : Bool) (i : Q) : Super Q :=
  LinearMap.toContinuousLinearMap {
    toFun X := holePhase p • (klein Q * X * act p i)
    map_add' _ _ := by simp only [mul_add,add_mul,smul_add]
    map_smul' z X := by rw [mul_smul_comm,smul_mul_assoc,smul_comm]; rfl
  }

theorem first_apply (p : Bool) (i : Q) (X : Carrier Q) :
    first p i X = (-Complex.I) • (klein Q * act p i * X) := rfl

theorem second_apply (p : Bool) (i : Q) (X : Carrier Q) :
    secondSide p i X = holePhase p • (klein Q * X * act p i) := rfl

def sideAct (p : Bool) (i : Bool × Q) : Super Q :=
  if i.1 then secondSide p i.2 else first p i.2

def splitOcc (r : State Q) (i : Bool × Q) : Bool := if i.1 then !(r i.2) else r i.2

def projectorAt (r : State Q) : Carrier Q := fun s t => if s = r then (if t = r then 1 else 0) else 0

def evaluateAt (r : State Q) : Super Q →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun T := T (projectorAt r) r r
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

def twoSides (r : State Q) : Fermions (Bool × Q) (Super Q) where
  creation := sideAct true
  removal := sideAct false
  vacuum := evaluateAt r

#print axioms TwistedVacuum.Carrier
#print axioms TwistedVacuum.Super
#print axioms TwistedVacuum.first
#print axioms TwistedVacuum.holePhase
#print axioms TwistedVacuum.secondSide
#print axioms TwistedVacuum.first_apply
#print axioms TwistedVacuum.second_apply
#print axioms TwistedVacuum.sideAct
#print axioms TwistedVacuum.splitOcc
#print axioms TwistedVacuum.projectorAt
#print axioms TwistedVacuum.evaluateAt
#print axioms TwistedVacuum.twoSides

end TwistedVacuum
end

/-! All four oriented quadratic actions. Both mixed creation-removal terms have a minus sign. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem odd_cancel (p : Bool) (i : Q) : klein Q * act p i * klein Q = -act p i := by
  rw [klein_odd,neg_mul,Matrix.mul_assoc,klein_unit,mul_one]

theorem first_first (p q : Bool) (i j : Q) (X : Carrier Q) :
    (first p i * first q j) X = act p i * act q j * X := by
  rw [mul_apply_eq_comp,first_apply,first_apply,mul_smul_comm,smul_smul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,odd_cancel,neg_mul_neg,Complex.I_mul_I,
    neg_mul,neg_mul,neg_smul,one_smul,neg_neg]

theorem second_second (p q : Bool) (i j : Q) (X : Carrier Q) :
    (secondSide p i * secondSide q j) X = (holePhase p * holePhase q) • (X * (act q j * act p i)) := by
  rw [mul_apply_eq_comp,second_apply,second_apply,mul_smul_comm,smul_mul_assoc,
    smul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,klein_unit,one_mul,Matrix.mul_assoc]

theorem first_second (p q : Bool) (i j : Q) (X : Carrier Q) :
    (first p i * secondSide q j) X = (Complex.I * holePhase q) • (act p i * X * act q j) := by
  rw [mul_apply_eq_comp,first_apply,second_apply,mul_smul_comm,smul_smul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,odd_cancel,neg_mul,neg_mul,neg_mul,
    neg_smul,smul_neg,neg_neg]

theorem second_first (p q : Bool) (i j : Q) (X : Carrier Q) :
    (secondSide p i * first q j) X = -(Complex.I * holePhase p) • (act q j * X * act p i) := by
  rw [mul_apply_eq_comp,second_apply,first_apply,mul_smul_comm,smul_mul_assoc,
    smul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,klein_unit,one_mul,mul_neg,
    mul_comm (holePhase p)]

theorem opposite_add (p q : Bool) (i j : Q) : first p i * secondSide q j +
    secondSide q j * first p i = 0 := by
  ext1 X
  rw [add_apply,first_second,second_first,neg_smul,
    add_neg_cancel,zero_apply]

#print axioms TwistedVacuum.odd_cancel
#print axioms TwistedVacuum.first_first
#print axioms TwistedVacuum.second_second
#print axioms TwistedVacuum.first_second
#print axioms TwistedVacuum.second_first
#print axioms TwistedVacuum.opposite_add

end TwistedVacuum
end

/-! Normal ordering on the reflected copy. The only contact in the drift is the trace. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def many (H : Mat Q) : Carrier Q := ∑ i, ∑ j, H i j • (act true i * act false j)

theorem many_star (H : Mat Q) (hh : star H = H) : (many H)ᴴ = many H := by
  simp only [many,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul,act_star,Bool.not_true,Bool.not_false]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : star (H j i) = H i j := congrFun (congrFun hh i) j
  rw [e]

theorem in_order (i j : Q) :
    - (act false j * act true i) =
      act true i * act false j - (if i = j then (1 : Carrier Q) else 0) := by
  have e := act_car (true,i) (false,j)
  have h : act true i * act false j + act false j * act true i =
      (if i = j then (1 : Carrier Q) else 0) := by
    by_cases he : i = j <;> simpa [contraction,he] using e
  rw [← h]
  abel

theorem cancelled (H : Mat Q) (ht : Matrix.trace H = 0) :
    (∑ i, ∑ j, H i j • (-(act false j * act true i))) = many H := by
  simp only [in_order,smul_sub,Finset.sum_sub_distrib,many]
  have eq : (∑ i, ∑ j, H i j • (if i = j then (1 : Carrier Q) else 0)) = 0 := by
    simp only [smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [← Finset.sum_smul]
    change Matrix.trace H • (1:Carrier Q) = 0
    rw [ht,zero_smul]
  rw [eq,sub_zero]

theorem resolved_right (H : Mat Q) (ht : Matrix.trace H = 0) (X : Carrier Q) :
    (∑ i, ∑ j, (-H i j) • ((secondSide true i * secondSide false j) X)) = X * many H := by
  rw [← cancelled H ht]
  simp only [second_second,holePhase,ite_true,Bool.false_eq_true,ite_false,
    neg_mul,Complex.I_mul_I,neg_neg,one_smul,neg_smul,Finset.mul_sum,
    mul_smul_comm,mul_neg,smul_neg]

theorem resolved_left (H : Mat Q) (X : Carrier Q) :
    (∑ i, ∑ j, H i j • ((first true i * first false j) X)) = many H * X := by
  simp only [first_first,many,Finset.sum_mul,smul_mul_assoc]

#print axioms TwistedVacuum.many
#print axioms TwistedVacuum.many_star
#print axioms TwistedVacuum.in_order
#print axioms TwistedVacuum.cancelled
#print axioms TwistedVacuum.resolved_right
#print axioms TwistedVacuum.resolved_left

end TwistedVacuum
end

/-! One boundary vector supplies both a creation channel and a removal channel. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def component (b : Bool) (z : ℂ) := if b then z else star z

def emit (p : Bool) (v : Q → ℂ) : Carrier Q := ∑ i, component p (v i) • act p i

theorem component_star (p : Bool) (z : ℂ) : star (component p z) = component (!p) z := by
  cases p <;> simp [component]

theorem emit_star (p : Bool) (v : Q → ℂ) : (emit p v)ᴴ = emit (!p) v := by
  simp only [emit,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,component_star,act_star]

theorem emit_square (p : Bool) (v : Q → ℂ) (X : Carrier Q) :
    both (emit p v) (emit p v) X =
      ∑ i, ∑ j, (component p (v i) * component (!p) (v j)) •
        (act p i * X * act (!p) j) := by
  rw [both_apply,emit_star]
  unfold emit
  rw [Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm (component (!p) _)]

theorem emit_create (v : Q → ℂ) (X : Carrier Q) :
    both (emit true v) (emit true v) X =
      ∑ i, ∑ j, (v i * star (v j)) • (act true i * X * act false j) := by
  rw [emit_square]
  rfl

theorem emit_remove (v : Q → ℂ) (X : Carrier Q) :
    both (emit false v) (emit false v) X =
      ∑ i, ∑ j, (v i * star (v j)) • (act false j * X * act true i) := by
  rw [emit_square,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm]
    rfl

#print axioms TwistedVacuum.component
#print axioms TwistedVacuum.emit
#print axioms TwistedVacuum.component_star
#print axioms TwistedVacuum.emit_star
#print axioms TwistedVacuum.emit_square
#print axioms TwistedVacuum.emit_create
#print axioms TwistedVacuum.emit_remove

end TwistedVacuum
end

#print axioms TwistedVacuum.Mat
#print axioms TwistedVacuum.Map
#print axioms TwistedVacuum.both
#print axioms TwistedVacuum.both_apply
#print axioms TwistedVacuum.combine
#print axioms TwistedVacuum.quantize
