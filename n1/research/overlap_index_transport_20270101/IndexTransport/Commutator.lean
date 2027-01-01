import IndexTransport.Rotate

/-! Every transverse commutator retains its exact operator norm. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
namespace IndexTransport

open XuGap.ActualU1MatrixSpectralU01 (unitary_norm)
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem unit_mul (A B : Matrix I I ℂ) (p : star A*A = 1) : ‖A*B‖ = ‖B‖ := by
  refine le_antisymm ((norm_mul_le _ _).trans (by rw [unitary_norm A p, one_mul])) ?_
  have e := norm_mul_le (star A) (A*B)
  rwa [← mul_assoc,p,one_mul,norm_star,unitary_norm A p,one_mul] at e

variable {n : ℕ} [NeZero n] (U : Config n) {z : Fin 4 → ℂ} (p : Circular z)

include p in
theorem square_norm (μ ν : Fin 4) :
    ‖changed U z μ * changed U z ν - changed U z ν * changed U z μ‖ =
    ‖shift U μ * shift U ν - shift U ν * shift U μ‖ := by
  by_cases h : μ = ν
  · simp [h]
  rw [product U z h,product U z (Ne.symm h),
    (boundary_comm ν μ (z ν) (z μ)).eq, ← mul_sub]
  apply unit_mul
  rw [star_mul, mul_assoc,← mul_assoc (star (boundary _ _ μ)),left p μ,one_mul,left p ν]

theorem small (β : ℝ) (g : gaugeDensity β U ≠ 0) :
    Small (rotate U p) := by
  intro μ ν h
  change ‖changed U z μ * changed U z ν - changed U z ν * changed U z μ‖ ≤ _
  rw [square_norm U p]
  exact shift_commutator_admitted β U g μ ν h

end IndexTransport

#print axioms IndexTransport.unit_mul
#print axioms IndexTransport.square_norm
#print axioms IndexTransport.small
