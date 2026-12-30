import SpinTurn

/-! Compose orientation-preserving lifts of signed axis tables. The
target spin matrices and chirality are those of the physical frame. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat
namespace Actual1655.EvenFlux

def SpinLift (f g : Axis → Axis × Bool) : Prop :=
  ∃ Y : Op SpinIdx, Y ∈ unitary (Op SpinIdx) ∧
    (∀ i, axisMatrix (f i) * Y = Y * axisMatrix (g i)) ∧ grading * Y = Y * grading

theorem SpinLift.trans {f g k : Axis → Axis × Bool} (a : SpinLift f g) (b : SpinLift g k) :
    SpinLift f k := by
  obtain ⟨U,u,r,c⟩ := a
  obtain ⟨V,v,s,d⟩ := b
  refine ⟨U*V,(unitary _).mul_mem u v,fun i => ?_,?_⟩
  · rw [← mul_assoc,r,mul_assoc,s,mul_assoc]
  rw [← mul_assoc,c,mul_assoc,d,mul_assoc]

theorem spin_lift_turn (f : Axis → Axis × Bool) (a b : Axis) :
    SpinLift f (fun i => quarterAxis a b (f i)) := by
  obtain ⟨U,u,r,c⟩ := quarter_lift a b
  exact ⟨U,u,fun i => r (f i),c⟩

theorem spin_lift_clear (f : Axis → Axis × Bool) (i : Axis) :
    SpinLift f (spinClear f i) := by
  have first := spin_lift_turn f (f i).1 i
  unfold spinClear
  cases h : (f i).2
  · simpa only [h,Bool.false_eq_true,if_false] using first
  simp only [if_true]
  exact (first.trans (spin_lift_turn _ i 3)).trans (spin_lift_turn _ i 3)

theorem spin_iso (p : Equiv.Perm Axis) (s : Axis → Bool) (orient : SpinPositive p s) :
    ∃ Y : Op SpinIdx, Y ∈ unitary (Op SpinIdx) ∧
      (∀ i, signedGamma p s i * Y = Y * gammaOp i) ∧ grading * Y = Y * grading := by
  have e : SpinLift (fun i => (p i,s i)) (spinReduced p s) :=
    ((spin_lift_clear _ 0).trans (spin_lift_clear _ 1)).trans (spin_lift_clear _ 2)
  obtain ⟨Y,u,r,c⟩ := e
  refine ⟨Y,u,fun i => ?_,c⟩
  have h := r i
  rw [orient i] at h
  exact h

#print axioms SpinLift.trans
#print axioms spin_lift_turn
#print axioms spin_lift_clear
#print axioms spin_iso
end Actual1655.EvenFlux
