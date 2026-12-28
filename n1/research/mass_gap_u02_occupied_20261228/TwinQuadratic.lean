import XuGap.QuadraticRotation
import XuGap.WholePairs
import XuGap.VacuumParity

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The quadratic terms insert one whole pair into each copy
-/

variable {n : ℕ}

theorem paired_twice (x : Line n) (F : Twins (Slot n)) (a b : Bra (Slot n)) :
    pairedWord x (pairedWord x F) a b = 2 * F (x.put a) (x.put b) := by
  rw [paired_eval,paired_eval,paired_eval,x.nilpotent,x.nilpotent,map_zero,
    LinearMap.zero_apply,map_zero,zero_add,add_zero,two_mul]

theorem both_put (x : Line n) (F : Twins (Slot n)) (a b : Bra (Slot n)) :
    F (x.put a) (x.put b) =
    F (centered charge (partner x.row) (centered charge x.row a))
      (centered charge (partner x.row) (centered charge x.row b)) := by
  rw [Line.put_apply,Line.put_apply,map_smul F,LinearMap.smul_apply,map_smul,
    smul_smul,neg_mul_neg,x.square,one_smul]

theorem put_parity (x : Line n) {a : Bra (Slot n)} {d : Bool}
    (h : parity a = signOf d • a) :
    parity (x.put a) = signOf d • x.put a := by
  rw [Line.put_apply,map_smul, next_parity (next_parity h _),Bool.not_not,smul_comm]

theorem split_twice (x : Line n) (F : Twins (Slot n)) (a b : Bra (Slot n))
    {d : Bool} (h : parity a = signOf d • a) :
    splitWord x (splitWord x F) a b = -(2 * F (x.put a) (x.put b)) := by
  rw [both_put,split_eval _ _ _ _ _ h,split_eval _ _ _ _ _ (next_parity h _),
    split_eval _ _ _ _ _ (next_parity h _)]
  simp only [centered_repeat charge_transpose, map_zero,LinearMap.zero_apply,
    centered_anti charge_transpose x.row (partner x.row),map_neg,LinearMap.neg_apply]
  cases d <;> rw [signOf] <;> simp only [Bool.not_false,Bool.not_true,signOf] <;> ring

theorem evaluate_second (T : OnTwins (Slot n)) (F : Twins (Slot n)) (a b : Bra (Slot n)) :
    secondOrder T F a b = F a b + T F a b + 2⁻¹ * T (T F) a b := by
  simp only [secondOrder,LinearMap.add_apply,LinearMap.smul_apply,
    Module.End.one_apply,Module.End.mul_apply,smul_eq_mul]

theorem paired_second (x : Line n) (F : Twins (Slot n)) (a b : Bra (Slot n)) :
    secondOrder (pairedWord x) F a b = F (a + x.put a) (b + x.put b) := by
  rw [evaluate_second,paired_twice,paired_eval,map_add F,LinearMap.add_apply,map_add,map_add]
  ring

theorem split_second (x : Line n) (F : Twins (Slot n)) (a b : Bra (Slot n))
    {d : Bool} (h : parity a = signOf d • a) :
    secondOrder (Complex.I • splitWord x) F a b =
    F a b + Complex.I * signOf d *
      (F (centered charge x.row a) (centered charge (partner x.row) b) -
       F (centered charge (partner x.row) a) (centered charge x.row b)) +
    F (x.put a) (x.put b) := by
  rw [evaluate_second]
  simp only [LinearMap.smul_apply,map_smul,smul_eq_mul]
  rw [split_twice _ _ _ _ h,split_eval _ _ _ _ _ h]
  rw [← mul_assoc Complex.I Complex.I,← pow_two,Complex.I_sq]
  ring

#print axioms XuGap.OriginalMeasure.Occupied.paired_twice
#print axioms XuGap.OriginalMeasure.Occupied.both_put
#print axioms XuGap.OriginalMeasure.Occupied.put_parity
#print axioms XuGap.OriginalMeasure.Occupied.split_twice
#print axioms XuGap.OriginalMeasure.Occupied.evaluate_second
#print axioms XuGap.OriginalMeasure.Occupied.paired_second
#print axioms XuGap.OriginalMeasure.Occupied.split_second

end XuGap.OriginalMeasure.Occupied
