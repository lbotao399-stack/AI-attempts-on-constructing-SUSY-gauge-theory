import XuGap.PhysicalProbe

/-!
# One of the two physical rows per label, before lifting
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

def rowChoice (x : PairLabel n) : ReplicaProbe (Slot n) := (x.row,x.mate)

theorem centered_choices (l : List (PairLabel n)) :
    slotChoices physicalProbe l =
    (slotChoices rowChoice l).map (List.map centeredRow) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [slotChoices,slotChoices,ih,List.map_append,List.map_map,List.map_map,
      List.map_map,List.map_map]
    rfl

def amplitude (D : Op n) (b : List (Slot n → ℂ)) :=
  singleValue (jointOrder (slotOrder n)) (pairPencil charge D 0) (b.map centeredRow)

omit [NeZero n] in
theorem amplitude_value (D : Op n) (b : List (Slot n → ℂ)) :
    amplitude D b = pairedIntegral D 0 (singleRows b).rows := by
  rw [amplitude,singleValue,singleRows_map]
  rfl

theorem amplitude_weighted (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (b : List (r.slots → ℂ)) :
    originalCorrected r U (singleRows b).rows =
      (ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ) * amplitude (r.actualD U) b := by
  rw [originalCorrected,originalJoint,amplitude_value,pairedIntegral,pairPencil_zero]
  rfl

theorem jointValue_partner {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ}
    (o : I ≃ Fin N) (hn : 0 < N) {A : CBlock (I ⊕ I)} {J : CBlock I}
    (hj : barBlock (jointForm J J) = jointForm J J)
    (ho : Jᵀ * J = 1) (hd : J.det = 1) (ha : respectsJ (jointForm J J) A)
    (l : List (I ⊕ I → ℂ)) :
    singleValue (jointOrder o) A (l.map (partner (jointForm J J))) =
      conj (singleValue (jointOrder o) A l) :=
  singleValue_partner _ (by omega) hj (joint_orthogonal ho) (joint_det_one hd) ha l

theorem amplitude_partner {D : Op n} (hd : pairShape D) (b : List (Slot n → ℂ)) :
    amplitude D (b.map (partner (originalJ n))) = conj (amplitude D b) := by
  have eq : (b.map (partner (originalJ n))).map centeredRow =
      (b.map centeredRow).map (partner (jointJ n)) := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun _ _ => (centered_partner _ _).symm
  rw [amplitude,amplitude,eq]
  exact jointValue_partner _ (slotCount_pos n) (jointJ_bar n)
    (originalJ_orthogonal n) (originalJ_det n) (hd.real (pairShape_zero n)) _

end XuGap

#print axioms XuGap.centered_choices
#print axioms XuGap.amplitude_value
#print axioms XuGap.amplitude_weighted
#print axioms XuGap.jointValue_partner
#print axioms XuGap.amplitude_partner
