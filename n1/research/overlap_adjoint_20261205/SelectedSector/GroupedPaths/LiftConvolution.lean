import GroupedPaths.LiftDefect

/-! Group by the full integer sum, before any finite-volume quotient. An absolute double series licenses the reindexing and both iterated sums. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
variable {n : ℕ} [NeZero n] {α : ℝ}
variable {Ω : Type} {U : Ω → Config n} {δ : ℝ}

def splitLift : LiftVector × LiftVector ≃ LiftVector × LiftVector where
  toFun p := (p.2,p.1-p.2)
  invFun p := (p.1+p.2,p.1)
  left_inv p := by simp
  right_inv p := by simp

variable (F G : LiftKernel α) (ha : 0 ≤ α)

def LiftKernel.convolve (v : LiftVector) := ∑' z, F.coeff z * G.coeff (v-z)

include ha in
theorem LiftKernel.paired (f : LiftVector → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    Summable (fun p : LiftVector × LiftVector => F.coeff p.1 * G.coeff p.2 * f (p.1+p.2)) := by
  have h := (F.plain ha).mul_of_nonneg (G.plain ha)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply Summable.of_norm_bounded h
  intro p
  rw [norm_mul,norm_mul]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hf _)

include ha in
theorem LiftKernel.regroup (f : LiftVector → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    Summable (fun v => F.convolve G v * f v) ∧
    ∑' p : LiftVector × LiftVector, F.coeff p.1 * G.coeff p.2 * f (p.1+p.2) =
    ∑' v, F.convolve G v * f v := by
  let R (p : LiftVector × LiftVector) := F.coeff p.1 * G.coeff p.2 * f (p.1+p.2)
  have s : Summable (R ∘ splitLift) := splitLift.summable_iff.mpr (F.paired G ha f hf)
  have e (v : LiftVector) : (∑' z, (R ∘ splitLift) (v,z)) = F.convolve G v * f v := by
    simp only [Function.comp_apply,R,splitLift,Equiv.coe_fn_mk,add_sub_cancel,
      LiftKernel.convolve,tsum_mul_right]
  refine ⟨s.prod.congr e, ?_⟩
  exact ((splitLift.tsum_eq R).symm.trans s.tsum_prod).trans (tsum_congr e)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.splitLift
#print axioms XuGap.GroupedPaths.LiftKernel.convolve
#print axioms XuGap.GroupedPaths.LiftKernel.paired
#print axioms XuGap.GroupedPaths.LiftKernel.regroup
