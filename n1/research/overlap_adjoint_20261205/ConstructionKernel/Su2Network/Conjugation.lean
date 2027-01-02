import Su2Network.Bracket

/-! The exponential action is identified in the actual adjoint representation by a constant conjugated path. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open NormedSpace in
theorem conjugation (z : Fin 3 → ℂ) (j : Fin 3) :
    column j (exp ℂ (adjointAxis z)) =
      exp ℂ (fundamentalAxis z) * colorBasis j * exp ℂ (-fundamentalAxis z) := by
  let A := fundamentalAxis z
  let T := adjointAxis z
  let g := fun t : ℂ => column j (exp ℂ (t • T))
  let p := fun t : ℂ => exp ℂ (t • (-A)) * g t * exp ℂ (t • A)
  have hg (t : ℂ) : HasDerivAt g (A * g t - g t * A) t := by
    have hh := (column j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' T t)
    change HasDerivAt g (column j (adjointAxis z * exp ℂ (t • T))) t at hh
    rwa [bracket] at hh
  have hp (t : ℂ) : HasDerivAt p 0 t := by
    have hh := ((hasDerivAt_exp_smul_const (-A) t).mul (hg t)).mul
      (hasDerivAt_exp_smul_const' A t)
    convert hh using 1
    noncomm_ring
  have he := is_const_of_deriv_eq_zero (f:=p) (fun t => (hp t).differentiableAt)
    (fun t => (hp t).deriv) 1 0
  simp only [p,g,one_smul,zero_smul,NormedSpace.exp_zero,column_one,one_mul,mul_one] at he
  have hi : exp ℂ A * exp ℂ (-A) = 1 := by
    rw [← Matrix.exp_add_of_commute ℂ _ _ ((Commute.refl _).neg_right),
      add_neg_cancel,NormedSpace.exp_zero]
  change column j (exp ℂ T) = exp ℂ A * colorBasis j * exp ℂ (-A)
  rw [← he,← mul_assoc,← mul_assoc,hi,one_mul,mul_assoc,hi,mul_one]

theorem chart_adjoint (t : Fin 3 → ℝ) :
    adMatrix (chartSU2 t) = NormedSpace.exp ℂ (adjointAxis (fun i => t i)) := by
  apply column_unique
  intro j
  rw [conjugation]
  change (∑ i, (adjColor (chartSU2 t) i j:ℂ) • colorBasis i) = _
  rw [← adjoint_expand]
  exact congrArg (fundamental (chartSU2 t) * colorBasis j * ·)
    (exp_skew _ (fundamental_skew t))

def moveSU2 (U : Config n) (t : Label n → ℝ) : Config n :=
  fun e => U e * chartSU2 (fun i => t (e,i))

theorem real_chart (U : Config n) (t : Label n → ℝ) :
    move U (fun a => t a) = actual (moveSU2 U t) := by
  funext e
  rw [actual,moveSU2,adjoint_mul,chart_adjoint]
  rfl

theorem startSU2 (U : Config n) : moveSU2 U 0 = U := by
  funext e
  have h : chartSU2 0 = 1 := by
    apply ActualSU2HaarU01.mat_injective
    change NormedSpace.exp ℂ (fundamentalAxis (fun _ => 0)) = 1
    simp [fundamentalAxis,NormedSpace.exp_zero]
  change U e * chartSU2 0 = U e
  rw [h,mul_one]

end XuGap.Su2Construction.Network
end
