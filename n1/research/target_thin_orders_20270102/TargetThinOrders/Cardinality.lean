import TargetThinOrders.Identity

/-! No factorial in the reverse estimate. Count each occupied set only in its inherited order. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter MeasureTheory Paper
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability
open TargetThinVolume (vacuum)
open TargetLocalPairMass TargetOccupationCoefficients
open TargetThinGluino TargetThinNull TargetThinAnnihilator TargetThinPressure
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
theorem roster_size (N : ℕ+) : (roster N).length = 6 * N.val^4 := by
  rw [roster,Finset.length_toList,Finset.card_univ]
  simp only [Slot, Paper.Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,ZMod.card]
  ring

theorem count (N : ℕ+) (j : ℕ) :
    (stratum N j).card = (6 * N.val^4).choose j := by
  have e : stratum N j = (List.sublistsLen j (roster N)).toFinset := by
    ext l
    simp only [stratum,mem_filter,orderedSets,List.mem_toFinset,List.mem_sublists,
      List.mem_sublistsLen,eq_comm (a := j)]
  rw [e,List.toFinset_card_of_nodup (List.nodup_sublistsLen _ (unique N)),
    List.length_sublistsLen,roster_size]

theorem reverse_order (β : ℝ) (hc : IsCutoff c) {j : ℕ} {B : ℝ}
    (h : ∀ P : List (Component N), P.length ≤ 2*j →
      centeredPrice β c P ≤ B * ‖vacuum N β c‖) :
    ‖(nativePoly N β c true).coeff j‖ ≤ ((6*N.val^4).choose j : ℝ) * B := by
  have hv : 0 < ‖vacuum N β c‖ := norm_pos_iff.mpr (nativeVacuum_ne N β c hc)
  apply le_of_mul_le_mul_right _ hv
  rw [← occupation β hc N j,← count,mul_assoc]
  refine (sum_le_sum (s := stratum N j)
    (g := fun _ => B * ‖vacuum N β c‖) (fun l hl => h (slots l) ?_)).trans_eq ?_
  · rw [slots_length, (membership hl).2.1]
  · rw [sum_const,nsmul_eq_mul]

end
end TargetThinOrders

#print axioms TargetThinOrders.roster_size
#print axioms TargetThinOrders.count
#print axioms TargetThinOrders.reverse_order
