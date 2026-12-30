import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
noncomputable section
namespace ActualHeatMidpoint432
open scoped Matrix ComplexConjugate BigOperators
variable {I Q J : Type} [Fintype I] [Fintype Q] [Fintype J]
abbrev Mat (I : Type) := Matrix I I ℂ

def component (p : Bool) (z : ℂ) : ℂ := if p then z else conj z

def emit (a : Bool → Q → Mat I) (p : Bool) (v : Q→ℂ) : Mat I :=
  ∑ i, component p (v i) • a p i

def both (P R M : Mat I) : Mat I := P*M*Rᴴ

def gramXY (s : J→ℝ) (v w : J→Q→ℂ) (i j : Q) : ℂ :=
  ∑ l, (s l : ℂ)*v l i*conj (w l j)

omit [Fintype Q] in
theorem gram_adjointXY (s : J→ℝ) (v w : J→Q→ℂ) (i j : Q) :
    conj (gramXY s v w i j) = gramXY s w v j i := by
  simp only [gramXY,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem component_star (p : Bool) (z : ℂ) : star (component p z) = component (!p) z := by
  cases p <;> simp [component]

omit [Fintype I] in
theorem emit_star (a : Bool → Q → Mat I)
    (ha : ∀ p i, (a p i)ᴴ = a (!p) i) (p : Bool) (v : Q→ℂ) :
    (emit a p v)ᴴ = emit a (!p) v := by
  simp only [emit,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,component_star,ha]

theorem emit_mixed (a : Bool → Q → Mat I)
    (ha : ∀ p i, (a p i)ᴴ = a (!p) i) (p : Bool) (v w : Q→ℂ) (M : Mat I) :
    both (emit a p v) (emit a p w) M =
      ∑ i, ∑ j, (component p (v i)*component (!p) (w j)) •
        (a p i*M*a (!p) j) := by
  rw [both,emit_star a ha]
  unfold emit
  rw [Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm (component (!p) _)]

theorem emit_createXY (a : Bool → Q → Mat I)
    (ha : ∀ p i, (a p i)ᴴ = a (!p) i) (v w : Q→ℂ) (M : Mat I) :
    both (emit a true v) (emit a true w) M =
      ∑ i, ∑ j, (v i*conj (w j)) • (a true i*M*a false j) := by
  rw [emit_mixed a ha]
  rfl

theorem emit_removeXY (a : Bool → Q → Mat I)
    (ha : ∀ p i, (a p i)ᴴ = a (!p) i) (v w : Q→ℂ) (M : Mat I) :
    both (emit a false v) (emit a false w) M =
      ∑ i, ∑ j, (w i*conj (v j)) • (a false j*M*a true i) := by
  rw [emit_mixed a ha,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm]
    rfl

omit [Fintype I] in
theorem resolve_gramXY (s : J→ℝ) (v w : J→Q→ℂ)
    (B : Q→Q→Mat I) :
    (∑ i, ∑ j, gramXY s v w i j • B i j) =
    ∑ l, s l • ∑ i, ∑ j, (v l i*conj (w l j)) • B i j := by
  simp only [gramXY,Finset.sum_smul,Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun l : J => fun i : Q =>
      ∑ j, s l • (v l i*conj (w l j)) • B i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_assoc,mul_smul,Complex.coe_smul]

/-- The actual adapted Wilson lower-row/upper-column creation block.
The twoSides crossed CAR product is the negative of the indicated
two-sided act (native Products.first_second). -/
theorem creation_resolvedXY (a : Bool→Q→Mat I)
    (ha : ∀ p i, (a p i)ᴴ = a (!p) i) (s : J→ℝ)
    (v w : J→Q→ℂ) (M : Mat I) (T : Q→Q→Mat I)
    (ht : ∀ i j, T i j = -(a true i*M*a false j)) :
    (∑ i, ∑ j, (-gramXY s v w i j) • T i j) =
      ∑ l, s l • both (emit a true (v l)) (emit a true (w l)) M := by
  simp only [ht,neg_smul,smul_neg,neg_neg,emit_createXY a ha]
  exact resolve_gramXY s v w _

/-- The Hermitian-conjugate Wilson upper-row/lower-column removal
block must use gramYX. Native Products.second_first supplies ht. -/
theorem removal_resolvedXY (a : Bool→Q→Mat I)
    (ha : ∀ p i, (a p i)ᴴ = a (!p) i) (s : J→ℝ)
    (v w : J→Q→ℂ) (M : Mat I) (T : Q→Q→Mat I)
    (ht : ∀ i j, T i j = -(a false j*M*a true i)) :
    (∑ i, ∑ j, (-gramXY s w v i j) • T i j) =
      ∑ l, s l • both (emit a false (v l)) (emit a false (w l)) M := by
  simp only [ht,neg_smul,smul_neg,neg_neg,emit_removeXY a ha]
  exact resolve_gramXY s w v _

/-- Literal left/right operator formulas in native TwoSides.lean. -/
def firstSide (K : Mat I) (a : Bool→Q→Mat I) (p : Bool) (i : Q) (M : Mat I) :=
  (-Complex.I : ℂ) • (K * a p i * M)

def secondSide (K : Mat I) (a : Bool→Q→Mat I) (p : Bool) (i : Q) (M : Mat I) :=
  (if p then -Complex.I else Complex.I) • (K * M * a p i)

variable [DecidableEq I]

omit [Fintype Q] in
theorem odd_cancel (K A : Mat I) (hK : K*K = 1) (hA : K*A = -(A*K)) :
    K*A*K = -A := by
  rw [hA,neg_mul,Matrix.mul_assoc,hK,mul_one]

omit [Fintype Q] in
theorem creation_cross (K : Mat I) (a : Bool→Q→Mat I)
    (hK : K*K=1) (ha : ∀ p i, K*a p i = -(a p i*K))
    (i j : Q) (M : Mat I) :
    firstSide K a true i (secondSide K a false j M) = -(a true i*M*a false j) := by
  simp only [firstSide,secondSide,Bool.false_eq_true,ite_false]
  rw [mul_smul_comm,smul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    odd_cancel K _ hK (ha true i),neg_mul,Complex.I_mul_I,neg_neg,one_smul,
    neg_mul,neg_mul]

omit [Fintype Q] in
theorem removal_cross (K : Mat I) (a : Bool→Q→Mat I)
    (hK : K*K=1) (i j : Q) (M : Mat I) :
    secondSide K a true i (firstSide K a false j M) = -(a false j*M*a true i) := by
  simp only [firstSide,secondSide,ite_true]
  rw [mul_smul_comm,smul_mul_assoc,smul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hK,one_mul,neg_mul_neg,Complex.I_mul_I,neg_smul,one_smul]

theorem creation_fullXY (K : Mat I) (a : Bool→Q→Mat I)
    (hK : K*K=1) (hodd : ∀ p i, K*a p i=-(a p i*K))
    (ha : ∀ p i, (a p i)ᴴ=a (!p) i)
    (s : J→ℝ) (v w : J→Q→ℂ) (M : Mat I) :
    (∑ i, ∑ j, (-gramXY s v w i j) •
      firstSide K a true i (secondSide K a false j M)) =
      ∑ l, s l • both (emit a true (v l)) (emit a true (w l)) M :=
  creation_resolvedXY a ha s v w M _ (fun i j=>creation_cross K a hK hodd i j M)

theorem removal_fullXY (K : Mat I) (a : Bool→Q→Mat I)
    (hK : K*K=1)
    (ha : ∀ p i, (a p i)ᴴ=a (!p) i)
    (s : J→ℝ) (v w : J→Q→ℂ) (M : Mat I) :
    (∑ i, ∑ j, (-gramXY s w v i j) •
      secondSide K a true i (firstSide K a false j M)) =
      ∑ l, s l • both (emit a false (v l)) (emit a false (w l)) M :=
  removal_resolvedXY a ha s v w M _ (fun i j=>removal_cross K a hK i j M)

#print axioms ActualHeatMidpoint432.gram_adjointXY
#print axioms ActualHeatMidpoint432.component_star
#print axioms ActualHeatMidpoint432.emit_star
#print axioms ActualHeatMidpoint432.emit_mixed
#print axioms ActualHeatMidpoint432.emit_createXY
#print axioms ActualHeatMidpoint432.emit_removeXY
#print axioms ActualHeatMidpoint432.resolve_gramXY
#print axioms ActualHeatMidpoint432.creation_resolvedXY
#print axioms ActualHeatMidpoint432.removal_resolvedXY
#print axioms ActualHeatMidpoint432.odd_cancel
#print axioms ActualHeatMidpoint432.creation_cross
#print axioms ActualHeatMidpoint432.removal_cross
#print axioms ActualHeatMidpoint432.creation_fullXY
#print axioms ActualHeatMidpoint432.removal_fullXY
end ActualHeatMidpoint432
