import XuGap.IntegratedSquare

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# One finite physical realization on each supported link configuration

Any paired frames in the original one-particle subspaces give the
same fields with the common empty-state phase. Saturation and every
deletion below refer to that very same original ket.
-/

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)

structure AtLinks : Prop where
  realized : ∃ V l m, EmptyState (n := r.geometry.n) V ∧ PairedFrame (posChir r.geometry.n) l ∧
    PairedFrame (wilsonSpace U) m ∧ wedge l V = reference r.geometry.n ∧ wedge m V = original U
  all_frames : ∀ V l m, EmptyState (n := r.geometry.n) V →
    PairedFrame (posChir r.geometry.n) l → PairedFrame (wilsonSpace U) m →
    (physicalPhi (wedge l V) (wedge m V) = occupiedPhi r U ∧
     bareSource U = times (contact r.geometry.n) (physicalPhi (wedge l V) (wedge m V)) ∧
     PhysicalSquare U (wedge l V) (wedge m V) ∧
     ∀ k (f : Fin k → Test r.slots),
       fieldWord U masslessTuning k f = Complex.I ^ k * fockForm (wedge l V)
         (actWord (originalColumn r.geometry.n) (List.ofFn f) (wedge m V)))
  leading : ∀ k (f : Fin k → Test r.slots), modeCount r U = k →
    (occupiedPhi r U (blade f) ≠ 0 ↔ seesModes r U f)
  attained : ∃ f : Fin (modeCount r U) → Test r.slots, occupiedPhi r U (blade f) ≠ 0
  supports : WordSupport r U (original U) ∧ WordSupport r U (occupiedPhi r U)
  contacts : ∀ l, bareSource U (letters l) ≠ 0 →
    ∃ s, Matches touched l s ∧ Surviving r U s ∧ occupiedPhi r U (letters s) ≠ 0
  raw : ∀ g, Deletes (original U) (r.physicalEquationRow U g) (-eqDual r g)
  centered : ∀ g, Deletes (occupiedPhi r U) (g ᵥ* overlap U) (g ᵥ* ((1-overlap U)*(-charge)))
  saturated : ∀ z l (i : Fin (List.length l)), modeCount r U = (l.eraseIdx i.val).length →
    (cutWeight (original U) z l i ≠ 0 ↔ Eligible r U z l i) ∧
    (cutWeight (occupiedPhi r U) z l i ≠ 0 ↔ Eligible r U z l i)

theorem at_links (ha : gaugeDensity r.beta U ≠ 0) : AtLinks r U where
  realized := physical_data r.geometry.even ha
  all_frames := by
    intro V l m v p q
    rw [phi_source]
    exact ⟨occupied_centered r.geometry.even ha v p q,occupied_contact r.geometry.even ha v p q,
      occupied_square r.geometry.even ha v p q,fun _ => occupied_raw r.geometry.even ha v p q⟩
  leading := by rw [phi_source]; exact fun _ => leading_exact r U ha
  attained := by rw [phi_source]; exact leading_exists r U ha
  supports := by rw [phi_source]; exact ⟨support_original r U ha,support_centered r U ha⟩
  contacts := by rw [phi_source]; exact raw_witness r U ha
  raw := physical_deletion r U ha
  centered := by rw [phi_source]; exact dx_deletion ha
  saturated := by
    rw [phi_source]
    exact fun z l i t => ⟨original_cut_iff r U ha z l i t,centered_cut_iff r U ha z l i t⟩

#print axioms XuGap.OriginalMeasure.Occupied.at_links

end XuGap.OriginalMeasure.Occupied
