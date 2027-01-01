import TargetReconstruction.Twisted.Nonneg

/-! The sharp lower bound for the absolute Wilson kernel with commuting translations. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open YM.CF
open scoped MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
theorem polar_lower (A : Op n) (s : IsSelfAdjoint A) (g : 1 ≤ A ^ 2) :
    1 ≤ cfc Real.sign A * A := by
  have fin := A.finite_real_spectrum
  have hc : ContinuousOn Real.sign (spectrum ℝ A) := fin.continuousOn _
  have sqb : ∀ t ∈ spectrum ℝ A, 1 ≤ t ^ 2 := by
    have := cfc_le_iff (fun _ : ℝ => (1:ℝ)) (fun x : ℝ => id x ^ 2) A
      continuousOn_const (continuousOn_id.pow 2) s
    rw [cfc_const_one ℝ A s, cfc_pow id 2 A continuousOn_id s, cfc_id ℝ A s] at this
    exact this.mp g
  have q := cfc_le_iff (fun _ : ℝ => (1:ℝ)) (fun x => Real.sign x * id x) A
    continuousOn_const (hc.mul continuousOn_id) s
  rw [cfc_const_one ℝ A s, cfc_mul Real.sign id A hc continuousOn_id, cfc_id ℝ A s] at q
  refine q.mpr fun x hx => ?_
  change 1 ≤ Real.sign x * x
  have b := sqb x hx
  rcases lt_trichotomy x 0 with h|h|h
  · rw [Real.sign_of_neg h]
    nlinarith
  · subst x
    norm_num at b
  · rw [Real.sign_of_pos h]
    nlinarith

theorem frame_lower (W : WilsonFrame n) (h : ∀ i j, Commute (W.T i) (W.T j)) :
    1 ≤ cfc Real.sign W.H * W.H := by
  apply polar_lower _ W.selfadjoint
  have a := W.gap (e := 0) fun i j _ => by
    unfold Switch
    rw [(h i j).eq]
    simp
  simpa using a

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.polar_lower
#print axioms TargetMagneticSupport.frame_lower
