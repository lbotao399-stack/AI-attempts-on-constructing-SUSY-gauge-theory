import WickJets.Color
import GroupedPaths.MeasurableEntries

/-! The input is a single varying SU(2) configuration with positive derivatives on positively oriented links. Unitarity supplies order zero. Inversion, orientation reversal and transport use the same rate. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
open scoped Matrix.Norms.L2Operator
variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K n : ℕ} [NeZero n] {u : E} {D α β δ : ℝ} {U : Ω → Config n}

structure Links (U : Ω → Config n) (K : ℕ) (u : E) (D : ℝ) where
  field : Ω → E → Config n
  center : ∀ z, field z u = U z
  measured : ∀ a l, MeasurableEntries (fun z => adMatrix (field z a l))
  smooth : ∀ z l, ContDiff ℝ K (fun a => adMatrix (field z a l))
  speed : ∀ z l a k, 1 ≤ k → k ≤ K →
    ‖iteratedFDeriv ℝ k (fun w => adMatrix (field z w l)) a‖ ≤ D^k

variable (V : Links U K u D) (z : Ω) (a : E) (x : Site n)

omit [NeZero n] in
theorem Links.forward (l : Link n) : priced K a D 1 (fun w => adMatrix (V.field z w l)) := by
  refine ⟨V.smooth z l,fun k hk => ?_⟩
  rw [mul_one]
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero]
    have e := Matrix.l2_opNorm_conjTranspose_mul_self (adMatrix (V.field z a l))
    rw [show (adMatrix (V.field z a l)).conjTranspose * adMatrix (V.field z a l) = 1 from
      adjoint_unitaryL _,norm_one] at e
    nlinarith [norm_nonneg (adMatrix (V.field z a l))]
  | succ k => exact V.speed z l a _ (Nat.succ_pos _) hk

theorem Links.step (s : Step) : priced K a D 1 (fun w => adMatrix (stepUnit (V.field z w) x s)) := by
  cases s with
  | inl j => exact V.forward z a (x,j)
  | inr j =>
    simp only [stepUnit,adjoint_inverse]
    exact (V.forward z a (retreat x j,j)).adj

theorem Links.step_measurable (s : Step) :
    MeasurableEntries (fun z => adMatrix (stepUnit (V.field z a) x s)) := by
  cases s with
  | inl j => exact V.measured a (x,j)
  | inr j =>
    simp only [stepUnit,adjoint_inverse]
    exact (V.measured a (retreat x j,j)).adjoint

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Links
#print axioms XuGap.WickJets.Links.forward
#print axioms XuGap.WickJets.Links.step
#print axioms XuGap.WickJets.Links.step_measurable
