import PairCoordinates
import PairWitness

/-! Use all eight real circle modes to remove neighborhoods of the periodic diagonal. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}


def chord : C(PairBox,ℝ) :=
  ∑ i : Fin 4, ∑ b : Bool, differenceSq (circleMode i b)

theorem chord_eq (x : PairBox) :
    chord x = ∑ i : Fin 4, ∑ b : Bool, (circleMode i b x.1 - circleMode i b x.2)^2 := by
  simp only [chord,ContinuousMap.sum_apply,differenceSq,ContinuousMap.coe_mk]

theorem chord_pos (x : PairBox) : 0 ≤ chord x := by
  rw [chord_eq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem chord_symm (x : PairBox) : chord x.swap = chord x := by
  rw [chord_eq,chord_eq]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _

theorem chord_distinct (x : PairBox) : 0 < chord x ↔ x ∈ distinctSites := by
  rw [lt_iff_le_and_ne,and_iff_right (chord_pos _),ne_comm,chord_eq]
  change _ ↔ ¬x.1.val - x.2.val ∈ periods
  have a (i : Fin 4) (b : Bool) :
      0 ≤ (circleMode i b x.1 - circleMode i b x.2)^2 := sq_nonneg _
  have u (i : Fin 4) : 0 ≤ ∑ b : Bool, (circleMode i b x.1 - circleMode i b x.2)^2 :=
    Finset.sum_nonneg fun b _ => a i b
  simp only [ne_eq,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => u i),
    Finset.sum_eq_zero_iff_of_nonneg (fun b _ => a _ b),Finset.mem_univ,
    forall_true_left,sq_eq_zero_iff,sub_eq_zero,same_modes]

#print axioms XuGap.MagneticGrid.Recovered.chord
#print axioms XuGap.MagneticGrid.Recovered.chord_eq
#print axioms XuGap.MagneticGrid.Recovered.chord_pos
#print axioms XuGap.MagneticGrid.Recovered.chord_symm
#print axioms XuGap.MagneticGrid.Recovered.chord_distinct

end XuGap.MagneticGrid.Recovered
end
