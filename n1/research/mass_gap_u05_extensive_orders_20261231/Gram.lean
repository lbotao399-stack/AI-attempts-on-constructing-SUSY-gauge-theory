import LinkVolume.HalfCycle
import XuGap.ActualU1MatrixSpectralU01

/-! The flat kinetic form contains all four directional norms, including after right multiplication by a test matrix. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk

theorem square_controls {I : Type} [DecidableEq I] [Fintype I] [Nonempty I]
    (B : Matrix I I ℂ) : ‖B‖^2 ≤ squareSum B := by
  rw [pow_two,← CStarRing.norm_star_mul_self]
  exact XuGap.ActualU1MatrixSpectralU01.posSemidef_norm_le_trace _
    (Matrix.posSemidef_conjTranspose_mul_self B)

theorem flat_gram (T : Op n) : squareSum (kinetic n * T) =
    ∑ μ, squareSum ((flatFrame n).diff μ * T) := by
  simp only [squareSum,star_mul,mul_assoc]
  rw [show star (kinetic n) * (kinetic n * T) = _ from
      (mul_assoc _ _ _).symm.trans (congrArg (· * T) kinetic_gram)]
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum,mul_assoc]

theorem flat_cost (g : Geometry) (T : Op g.n) :
    squareSum T ≤ (g.n:ℝ)^2 * squareSum (kinetic g.n * T) := by
  obtain ⟨A,h,e⟩ := flat_undo g 0
  have w := squareSum_product A ((flatFrame g.n).diff 0 * T)
  rw [← mul_assoc,h,one_mul] at w
  apply w.trans
  apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) e 2) _ (squareSum_nn _) (sq_nonneg _)
  rw [flat_gram]
  exact Finset.single_le_sum (f:=fun μ => squareSum ((flatFrame g.n).diff μ * T))
    (fun μ _ => squareSum_nn _) (Finset.mem_univ (0:Fin 4))

#print axioms LinkVolume.square_controls
#print axioms LinkVolume.flat_gram
#print axioms LinkVolume.flat_cost

end LinkVolume
end
