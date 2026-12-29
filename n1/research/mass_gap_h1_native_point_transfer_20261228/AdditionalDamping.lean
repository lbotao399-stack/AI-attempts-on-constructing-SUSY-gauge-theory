import D4Bridge.DecayingSpan
import XuGap.LocalDamping
import XuGap.CutRemainder

/-! An increase of the common damping order costs at most one, uniformly in the external cut. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


omit [CompleteSpace H] in
theorem lower_order (J : JointSpectrum H) (m k : ℕ) (D : H →L[ℂ] H) :
    J.lower (m+k) D = J.lower k (J.lower m D) := by
  rw [J.lower_eq,J.lower_eq,J.lower_eq,J.damp_add]
  conv_lhs =>
    lhs
    lhs
    rw [← J.damp_add, Nat.add_comm,J.damp_add]
  simp only [mul_assoc]

omit [CompleteSpace H] in
theorem larger_order (J : JointSpectrum H) {m k : ℕ} (h : m ≤ k)
    (D : ℝ → H →L[ℂ] H) (n : ℕ) :
    ‖J.dampedCut k D n‖ ≤ ‖J.dampedCut m D n‖ := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [JointSpectrum.dampedCut,lower_order]
  exact J.lower_cost _ _

theorem damped_local (C : MultipletChart Z F) (x : V) :
    ∃ k b, 0 ≤ b ∧ ∀ n, ‖J.dampedCut k (C.full x) n‖ ≤ b := by
  obtain ⟨k,D,hD⟩ := C.local_kernel x
  refine ⟨k,‖D‖,norm_nonneg _,?_⟩
  intro n
  have hn : 0 < 1+(n:ℝ) := by positivity
  rw [JointSpectrum.dampedCut,← hD _ hn,J.lower_restore _ _ hn]
  exact compress_contracts _ _ (J.cut_band _).contraction

#print axioms XuGap.NativeSchwartz.lower_order
#print axioms XuGap.NativeSchwartz.larger_order
#print axioms XuGap.NativeSchwartz.damped_local
end XuGap.NativeSchwartz
