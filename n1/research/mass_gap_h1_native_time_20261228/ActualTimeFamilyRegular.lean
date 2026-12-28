import XuGap.ActualSpectralPowerCore
import XuGap.GraphPower
noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)

theorem actualTimeFamily_regular (A : ℕ → ActualRapidBandMap T.resolution)
    (hder : ∀ r, gradedAction (actualN T) false ((A r).linear T.resolution) =
      (A (r+1)).linear T.resolution)
    (hlinear : ∀ r, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : T.resolution.smooth,
      ‖(A r).value T.resolution x‖^2 ≤ C^2*‖actualN T x‖^2) :
    EnergyRegular (actualN T) ((A 0).linear T.resolution) := by
  have hiter (r : ℕ) : ((gradedAction (actualN T) false)^r) ((A 0).linear T.resolution) =
      (A r).linear T.resolution := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ',Module.End.mul_apply,ih,hder]
  intro r
  obtain ⟨C,hC,h⟩ := hlinear r
  refine ⟨C,hC,fun x => ?_⟩
  rw [hiter]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact h x

#print axioms XuGap.actualTimeFamily_regular
end XuGap
