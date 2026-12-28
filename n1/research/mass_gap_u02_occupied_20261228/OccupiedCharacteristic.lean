import XuGap.PhysicalPhi

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Physical paired wedges in the original coefficient identity

The same empty state supplies both wedges. The characteristic
identity holds on the whole exterior algebra, at every occupied
rank and on either side of a zero of the overlap.
-/

variable {n k : ℕ} [NeZero n] {β : ℝ} {U : Config n}
    {l m : List (Test (Slot n))} {V : Ket (Slot n)}

def wedge (l : List (Test (Slot n))) (V : Ket (Slot n)) : Ket (Slot n) :=
  particleWord (pairedRows l) V

theorem physical_data (e : Even n) (ha : gaugeDensity β U ≠ 0) :
    ∃ V l m, EmptyState (n := n) V ∧ PairedFrame (posChir n) l ∧
      PairedFrame (wilsonSpace U) m ∧ wedge l V = reference n ∧ wedge m V = original U := by
  obtain ⟨W,w⟩ := vacuum_exists e
  obtain ⟨s,p⟩ := paired_frame (pos_quat (n := n))
  obtain ⟨t,q⟩ := paired_frame (wilson_quat ha)
  exact ⟨W,s,t,w,p,q,wedge_reference e p w,wedge_original e ha q w⟩

variable (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (v : EmptyState V) (h : PairedFrame (posChir n) l) (q : PairedFrame (wilsonSpace U) m)
include e ha v h q

theorem occupied_centered :
    physicalPhi (wedge l V) (wedge m V) = centeredSource U := by
  rw [wedge,wedge,wedge_reference e h v,wedge_original e ha q v,phi_unitary e,chart_original]

theorem occupied_contact :
    bareSource U = times (contact n) (physicalPhi (wedge l V) (wedge m V)) := by
  rw [occupied_centered e ha v h q,contact_restore]

theorem occupied_coefficient (f : Fin k → Test (Slot n)) :
    leftSourceCoefficient U masslessTuning k f =
      physicalPhi (wedge l V) (wedge m V) (sourceAction (contact n) (blade f)) := by
  rw [occupied_centered e ha v h q,exact_contact]

theorem occupied_raw (f : Fin k → Test (Slot n)) :
    fieldWord U masslessTuning k f = Complex.I ^ k *
      fockForm (wedge l V) (actWord (originalColumn n) (List.ofFn f) (wedge m V)) := by
  rw [wedge,wedge,wedge_reference e h v,wedge_original e ha q v,original_matrix_element e]

theorem occupied_auxiliary (f : Fin k → Test (Slot n)) :
    jointRead 0 (List.ofFn f) (original U) (gaussian (-charge)) = Complex.I ^ k *
      fockForm (wedge l V) (actWord (slotX n) (List.ofFn f) (wedge m V)) := by
  rw [← phi_coefficient,occupied_centered e ha v h q,centered_gaussian e,
    ← mul_assoc,← mul_pow,mul_neg,Complex.I_mul_I,neg_neg,one_pow,one_mul]

#print axioms XuGap.OriginalMeasure.Occupied.physical_data
#print axioms XuGap.OriginalMeasure.Occupied.occupied_centered
#print axioms XuGap.OriginalMeasure.Occupied.occupied_contact
#print axioms XuGap.OriginalMeasure.Occupied.occupied_coefficient
#print axioms XuGap.OriginalMeasure.Occupied.occupied_raw
#print axioms XuGap.OriginalMeasure.Occupied.occupied_auxiliary

end XuGap.OriginalMeasure.Occupied
