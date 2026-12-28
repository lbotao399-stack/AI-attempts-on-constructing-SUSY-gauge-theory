import XuGap.SourceCAR

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Centered and raw matrix elements on arbitrary ordered complex rows
-/

variable {n k : ℕ}

def originalColumn (n : ℕ) : Column (Slot n) :=
  slotX n + (slotY n).comp charge.vecMulLinear

theorem column_formula (f : Test (Slot n)) :
    originalColumn n f = slotX n f + slotY n (f ᵥ* charge) := rfl

theorem column_apply (f : Test (Slot n)) (W : Ket (Slot n)) (a : Bra (Slot n)) :
    originalColumn n f W a = -Complex.I * W (raw f a) := by
  rw [column_formula,LinearMap.add_apply,LinearMap.add_apply,slotX_apply,slotY_apply,
    centered_apply,map_add,mul_add,neg_mul,neg_mul,add_assoc,neg_add_cancel,add_zero]

def actWord {I : Type} (L : Column I) (l : List (Test I)) : Mode I := (l.map L).prod

theorem actWord_cons {I : Type} (L : Column I) (l : List (Test I)) (f : Test I) (W : Ket I) :
    actWord L (f::l) W = L f (actWord L l W) := rfl

theorem ordered_action (L : Column (Slot n)) (M : Op n)
    (h : ∀ f W a, L f W a = -Complex.I * W (centered M f a))
    (l : List (Test (Slot n))) (W : Ket (Slot n)) (a : Bra (Slot n)) :
    actWord L l W a = (-Complex.I)^l.length * W (visit M l a) := by
  induction l generalizing a with
  | nil => rw [List.length_nil,pow_zero,one_mul]; rfl
  | cons x l ih => rw [actWord_cons,h,ih,← mul_assoc,List.length_cons,pow_succ',visit_cons]

variable [NeZero n]

theorem phi_ordered (e : Even n) (W : Ket (Slot n)) (f : Fin k → Test (Slot n)) :
    chart n W (blade f) =
      fockForm (reference n) (actWord (slotX n) (List.ofFn f) W) := by
  rw [reference_bra e,ordered_action _ charge slotX_apply,List.length_ofFn]
  exact left_shift auxiliary_shear W f

theorem raw_ordered (e : Even n) (W : Ket (Slot n)) (f : Fin k → Test (Slot n)) :
    W (blade f) = Complex.I^k *
      fockForm (reference n) (actWord (originalColumn n) (List.ofFn f) W) := by
  have t (v : Test (Slot n)) (V : Ket (Slot n)) (a : Bra (Slot n)) :
      originalColumn n v V a = -Complex.I * V (centered 0 v a) := by
    rw [centered_zero,column_apply]
  rw [reference_bra e,ordered_action _ 0 t,List.length_ofFn,visit_blade,
    ← mul_assoc,← mul_pow,mul_neg,Complex.I_mul_I,neg_neg,one_pow,one_mul]

theorem original_matrix_element (e : Even n) (U : Config n) (f : Fin k → Test (Slot n)) :
    fieldWord U masslessTuning k f = Complex.I^k *
      fockForm (reference n) (actWord (originalColumn n) (List.ofFn f) (original U)) := by
  rw [← raw_ordered e,original,field_read]

#print axioms XuGap.OriginalMeasure.Occupied.column_formula
#print axioms XuGap.OriginalMeasure.Occupied.column_apply
#print axioms XuGap.OriginalMeasure.Occupied.actWord_cons
#print axioms XuGap.OriginalMeasure.Occupied.ordered_action
#print axioms XuGap.OriginalMeasure.Occupied.phi_ordered
#print axioms XuGap.OriginalMeasure.Occupied.raw_ordered
#print axioms XuGap.OriginalMeasure.Occupied.original_matrix_element

end XuGap.OriginalMeasure.Occupied
