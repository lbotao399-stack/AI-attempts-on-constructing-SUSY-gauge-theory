import XuGap.OccupiedCharacteristic

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The paired coefficients as matrix elements of the physical column

The sign σ multiplies the product of the two X's in source order.
Their two factors of −i account for the sign in Line.put.
-/

variable {n : ℕ}

def lineOperator (x : Line n) : Mode (Slot n) :=
  x.sign • (slotX n x.row * slotX n (partner x.row))

def pairProduct (l : List (Line n)) : Mode (Slot n) := (l.map lineOperator).prod

theorem line_apply (x : Line n) (W : Ket (Slot n)) (a : Bra (Slot n)) :
    lineOperator x W a = W (x.put a) := by
  rw [lineOperator,LinearMap.smul_apply,LinearMap.smul_apply,Module.End.mul_apply,
    slotX_apply,slotX_apply,← mul_assoc (-Complex.I),neg_mul_neg,Complex.I_mul_I,
    Line.put_apply,map_smul,smul_eq_mul,smul_eq_mul,neg_mul,one_mul,mul_neg,neg_mul]

theorem put_through (x : Line n) (l : List (Line n)) (a : Bra (Slot n)) :
    (l.map Line.put).prod (x.put a) = x.put ((l.map Line.put).prod a) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply,Module.End.mul_apply,ih,y.comm x]

theorem pair_apply (l : List (Line n)) (W : Ket (Slot n)) (a : Bra (Slot n)) :
    pairProduct l W a = W ((l.map Line.put).prod a) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    change lineOperator x (pairProduct l W) a = _
    rw [line_apply,ih,put_through,List.map_cons,List.prod_cons,Module.End.mul_apply]

theorem pair_bra (l : List (Line n)) : (l.map Line.put).prod 1 = pairedBra l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply,ih,pairedBra_cons]

variable [NeZero n]

def pairElement (Ω Ψ : Ket (Slot n)) (l : List (Line n)) :=
  fockForm Ω (pairProduct l Ψ)

theorem pair_element {β : ℝ} {U : Config n} (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (l : List (Line n)) :
    pairElement (reference n) (original U) l = (pairedValue U l : ℂ) := by
  rw [pairElement,reference_bra e,pair_apply,pair_bra,value_cast e ha]

#print axioms XuGap.OriginalMeasure.Occupied.line_apply
#print axioms XuGap.OriginalMeasure.Occupied.put_through
#print axioms XuGap.OriginalMeasure.Occupied.pair_apply
#print axioms XuGap.OriginalMeasure.Occupied.pair_bra
#print axioms XuGap.OriginalMeasure.Occupied.pair_element

end XuGap.OriginalMeasure.Occupied
