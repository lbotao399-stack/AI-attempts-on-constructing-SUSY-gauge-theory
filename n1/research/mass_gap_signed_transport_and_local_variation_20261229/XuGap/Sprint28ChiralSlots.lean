import XuGap.Sprint28ChainResidual
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Module.Pi

/-!
Coordinate realization in the spin-rotated plus basis of Words (1).
The canonical inputs are creators C and removals A, with their original
CAR. No mixed X identity or degree-wise transport is an input here.
-/
namespace XuGap.Sprint28.Chiral

variable {K E J S T : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (C A : J → E →ₗ[K] E) (plus : J → Bool)

def slot (i : J) := if plus i then C i else A i
def dual (i : J) := if plus i then A i else C i

variable [DecidableEq J]
    (ac : ∀ i j v, A i (C j v) + C j (A i v) = if i = j then v else 0)
    (cc : ∀ i j v, C i (C j v) + C j (C i v) = 0)
    (aa : ∀ i j v, A i (A j v) + A j (A i v) = 0)

include ac cc aa in
theorem slot_anti (i j : J) (v : E) :
    slot C A plus i (slot C A plus j v) = -slot C A plus j (slot C A plus i v) := by
  apply eq_neg_of_add_eq_zero_left
  by_cases h : i = j
  · subst j
    cases hp : plus i <;> simp [slot, hp, aa, cc]
  have f := ac i j v
  have g := ac j i v
  rw [if_neg h] at f
  rw [if_neg (Ne.symm h), add_comm] at g
  cases hi : plus i <;> cases hj : plus j <;> simp [slot, hi, hj, aa, cc, f, g]

include ac cc aa in
theorem slot_pair (i j : J) (v : E) :
    slot C A plus i (dual C A plus j v) + dual C A plus j (slot C A plus i v) =
      if i = j then v else 0 := by
  by_cases h : i = j
  · subst j
    cases hp : plus i
    · exact by simpa [slot, dual, hp] using ac i i v
    · exact by simpa [slot, dual, hp, add_comm] using ac i i v
  have f := ac i j v
  have g := ac j i v
  rw [if_neg h] at f
  rw [if_neg (Ne.symm h), add_comm] at g
  cases hi : plus i <;> cases hj : plus j <;> simp [slot, dual, hi, hj, h, aa, cc, f, g]

variable [Fintype J]

def rows : (J → K) →ₗ[K] (E →ₗ[K] E) where
  toFun x := ∑ i, x i • slot C A plus i
  map_add' := by
    intro x y
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
    generalize (Finset.univ : Finset J) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp only [Finset.sum_insert hi, smul_add, ih]

def test (j : J) : (J → K) →ₗ[K] K where
  toFun x := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def unitRow (i : J) (j : J) : K := if j = i then 1 else 0

theorem rows_apply (x : J → K) (v : E) :
    rows C A plus x v = ∑ i, x i • slot C A plus i v := by
  change (∑ i, x i • slot C A plus i) v = _
  rw [sum_at]
  rfl

theorem rows_unit (i : J) : rows C A plus (unitRow i) = slot C A plus i := by
  change (∑ j, unitRow (K := K) i j • slot C A plus j) = _
  rw [Finset.sum_eq_single i]
  · simp [unitRow]
  · intro j _ h
    simp [unitRow, h]
  · simp

include ac cc aa in
theorem rows_mixed (j : J) : Mixed (rows C A plus) (dual C A plus j) (test j) := by
  intro x v
  apply eq_sub_of_add_eq
  rw [rows_apply, rows_apply, map_sum, ← Finset.sum_add_distrib]
  simp only [map_smul, ← smul_add, slot_pair C A plus ac cc aa, smul_ite, smul_zero]
  rw [Finset.sum_eq_single j]
  · simp [test]
  · intro i _ h
    simp [h]
  · simp

include ac cc aa in
theorem rows_anti (x y : J → K) (v : E) :
    rows C A plus x (rows C A plus y v) = -rows C A plus y (rows C A plus x v) := by
  have single (i : J) : slot C A plus i (rows C A plus y v) =
      -rows C A plus y (slot C A plus i v) := by
    rw [rows_apply, rows_apply, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, slot_anti C A plus ac cc aa i j, smul_neg]
  rw [rows_apply C A plus x, rows_apply C A plus x, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, single, smul_neg]

omit [DecidableEq J] [Fintype J] in
theorem dual_bra (β : E →ₗ[K] K)
    (filled : ∀ i, plus i = true → ∀ v, β (A i v) = 0)
    (empty : ∀ i, plus i = false → ∀ v, β (C i v) = 0)
    (i : J) (v : E) : β (dual C A plus i v) = 0 := by
  cases h : plus i
  · simpa only [dual, h, Bool.false_eq_true, if_false] using empty i h v
  · simpa only [dual, h, if_true] using filled i h v

/-- A skew color generator preserves the chiral blocks. On plus group
by removal index. On minus group by creation index. -/
def bareFrame (L : J → J → K) (v : E) : E :=
  ∑ i, if plus i then ∑ j, L j i • C j (A i v)
                  else ∑ j, L i j • C i (A j v)

theorem bare_eq (L : J → J → K) (block : ∀ i j, plus i ≠ plus j → L i j = 0)
    (v : E) : bareFrame C A plus L v =
      physicalFrame (rows C A plus) Finset.univ (dual C A plus) unitRow plus L v := by
  unfold bareFrame physicalFrame
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases hi : plus i
  · simp only [Bool.false_eq_true, if_false, rows_unit, dual, hi]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    cases hj : plus j
    · simp [slot, hj]
    · simp [block i j (by simp [hi, hj])]
  · simp only [if_true, rows_unit, dual, hi]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    cases hj : plus j
    · simp [block j i (by simp [hi, hj])]
    · simp [slot, hj]

include ac cc aa in
/-- The cancellation for the original creation-removal representation.
Only the action on the measured rows remains when roots are fixed. -/
theorem bare_cancellation (β : E →ₗ[K] K)
    (filled : ∀ i, plus i = true → ∀ v, β (A i v) = 0)
    (empty : ∀ i, plus i = false → ∀ v, β (C i v) = 0)
    (L : J → J → K) (block : ∀ i j, plus i ≠ plus j → L i j = 0)
    (diag : ∀ i, L i i = 0) (skew : ∀ i j, L j i = -L i j)
    (a : T → J → K) (I : List T) (b : S → J → K) (o : List S) (v : E) :
    let X := rows C A plus
    let G := drift Finset.univ test (frameRows Finset.univ unitRow L)
    β (word X a I (word X b o (bareFrame C A plus L v))) +
      β (word X a I (vary X b (fun x => -G (b x)) o v)) =
      β (vary X a (G ∘ a) I (word X b o v)) := by
  have h := physical_retained (rows C A plus) Finset.univ (dual C A plus) test unitRow
    plus L (fun i _ => rows_mixed C A plus ac cc aa i)
    (fun i _ j _ hij => if_neg hij)
    (fun i _ => diag i) (fun i _ j _ => skew i j) (rows_anti C A plus ac cc aa)
    β (fun i _ => dual_bra C A plus β filled empty i) a I b (fun _ => 0) o v 0
  dsimp only at h
  rw [vary_fixed _ b _ o v (fun _ _ => rfl), ← bare_eq C A plus L block] at h
  simpa using h

end XuGap.Sprint28.Chiral

#print axioms XuGap.Sprint28.Chiral.slot
#print axioms XuGap.Sprint28.Chiral.dual
#print axioms XuGap.Sprint28.Chiral.slot_anti
#print axioms XuGap.Sprint28.Chiral.slot_pair
#print axioms XuGap.Sprint28.Chiral.rows
#print axioms XuGap.Sprint28.Chiral.test
#print axioms XuGap.Sprint28.Chiral.unitRow
#print axioms XuGap.Sprint28.Chiral.rows_apply
#print axioms XuGap.Sprint28.Chiral.rows_unit
#print axioms XuGap.Sprint28.Chiral.rows_mixed
#print axioms XuGap.Sprint28.Chiral.rows_anti
#print axioms XuGap.Sprint28.Chiral.dual_bra
#print axioms XuGap.Sprint28.Chiral.bareFrame
#print axioms XuGap.Sprint28.Chiral.bare_eq
#print axioms XuGap.Sprint28.Chiral.bare_cancellation
