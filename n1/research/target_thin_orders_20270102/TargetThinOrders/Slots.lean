import TargetThinOrders.Centered
import TargetOccupationCoefficients.Orders

/-! The actual positive and negative spin coordinates of each occupied line. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability
open TargetThinVolume (vacuum)
open TargetLocalPairMass TargetOccupationCoefficients
open TargetThinGluino TargetThinNull TargetThinAnnihilator TargetThinPressure
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
def slots : List (Slot N) → List (Component N)
  | [] => []
  | q::l => pairs N (q,false) :: pairs N (q,true) :: slots l

theorem slots_length (l : List (Slot N)) : (slots l).length = 2*l.length := by
  induction l with
  | nil => simp [slots]
  | cons q l ih => simp [slots,ih]; omega

theorem outside {q : Slot N} {l : List (Slot N)} (h : q ∉ l) (b : Bool) :
    pairs N (q,b) ∉ slots l := by
  induction l with
  | nil => simp [slots]
  | cons r l ih =>
    rw [List.mem_cons,not_or] at h
    simp [slots,h.1,ih h.2]

theorem slot_charge (q : Slot N) :
    charge N (pairs N (q,false)) (pairs N (q,true)) = 1 := by
  change onSpin chargeConj _ _ = _
  rw [charge_pairing,pairing_apply]
  simp

theorem slot_partner (q : Slot N) :
    partner (pairs N (q,true)) = pairs N (q,false) := by
  by_contra h
  exact one_ne_zero ((slot_charge q).symm.trans (charge_unique (Ne.symm h)))

theorem slot_flip (q : Slot N) :
    partner (pairs N (q,false)) = pairs N (q,true) := by
  rw [← slot_partner,partner_partner]

theorem front {i : Component N} {w : List (Component N)} (h : i ∉ w) :
    deriv (Sum.inl i) (centers (i::w)) =
      ((-1:ℂ)^w.length) • centers w := by
  induction w using List.reverseRecOn with
  | nil =>
    have e := deriv_center (Sum.inl i) i (centers [])
    rw [centers_absent (by simp)] at e
    simpa [centers] using e
  | append_singleton v j ih =>
    rw [List.mem_append,not_or,List.mem_singleton] at h
    rw [← List.cons_append,centers_snoc,deriv_center,if_neg (by exact h.2),
      zero_sub,ih h.1,smul_mul_assoc,centers_snoc,List.length_append,List.length_singleton,
      pow_succ,mul_neg_one,neg_smul]

end
end TargetThinOrders

#print axioms TargetThinOrders.slots
#print axioms TargetThinOrders.slots_length
#print axioms TargetThinOrders.outside
#print axioms TargetThinOrders.slot_charge
#print axioms TargetThinOrders.slot_partner
#print axioms TargetThinOrders.slot_flip
#print axioms TargetThinOrders.front
