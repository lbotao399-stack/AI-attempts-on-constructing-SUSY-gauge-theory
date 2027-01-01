import TargetBareClover.Bilinear
import TargetBareClover.Spin
import TargetReconstruction.Bare.Angle

/-! A single explicit centered reference on all 66 input coordinates of the target. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

def centered : Field → Bare
  | .bilinear b => bilinear b
  | .strength i j α => strength i j α

def reference : (Field → ℂ) →ₗ[ℂ] Bare := Fintype.linearCombination ℂ centered

theorem reference_apply (u : Field → ℂ) : reference u = ∑ l, u l • centered l := by
  rw [reference,Fintype.linearCombination_apply]

theorem reference_single (l : Field) : reference (Pi.single l 1) = centered l := by
  rw [reference_apply,Fintype.sum_eq_single l (fun j hj => by simp [hj]),
    Pi.single_eq_same,one_smul]

theorem reference_turn {A B : SL2} {M : Mat}
    (ha : RightAngle A B) (hm : Turns A B (M.map Int.cast))
    {U V : Links} (g : PulledBack M U V) (u : Field → ℂ) :
    evaluate U (reference (labelTurn A B M u)) =
    turnGluinos M (liftSpin A B) (evaluate V (reference u)) := by
  rw [labelTurn,Fintype.linearCombination_apply,reference_apply u]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro l _
  cases l with
  | bilinear b =>
      rw [reference_single]
      exact congrArg (fun z : Gluinos => u (.bilinear b) • z) (turn_bilinear M A B U V b).symm
  | strength i j α =>
      simp only [map_sum,map_smul,reference_single,centered]
      exact congrArg (fun z : Gluinos => u (.strength i j α) • z)
        (turn_strength (columns angleEntries ha hm) g (liftSpin A B) i j α).symm

theorem evaluate_apply (U : Links) (v : Bare) : evaluate U v = v.val U := rfl

theorem equivariant : Equivariant reference := by
  intro A B M ha hm u R hr U V g
  have e := (angleMatrix A B ha).unique hr hm
  subst R
  rw [← evaluate_apply,← evaluate_apply]
  exact reference_turn ha hm g u

theorem reflected (u : Field → ℂ) :
    BareReflected (reference u) (reference (labelAdjoint u)) := by
  intro τ ht U V g
  rw [← evaluate_apply,← evaluate_apply]
  rw [labelAdjoint,reference_apply u]
  simp only [map_sum,map_smul,map_smulₛₗ]
  apply Finset.sum_congr rfl
  intro l _
  cases l with
  | bilinear b =>
      rw [reference_single]
      exact congrArg (fun z : Gluinos => starRingEnd ℂ (u (.bilinear b)) • z)
        (reflect_bilinear ht U V b).symm
  | strength i j α =>
      simp only [map_sum,map_smul,reference_single,centered]
      exact congrArg (fun z : Gluinos => starRingEnd ℂ (u (.strength i j α)) • z)
        (reflect_strength ht g i j α).symm

end
end TargetBareClover

#print axioms TargetBareClover.centered
#print axioms TargetBareClover.reference
#print axioms TargetBareClover.reference_apply
#print axioms TargetBareClover.reference_single
#print axioms TargetBareClover.reference_turn
#print axioms TargetBareClover.equivariant
#print axioms TargetBareClover.reflected
