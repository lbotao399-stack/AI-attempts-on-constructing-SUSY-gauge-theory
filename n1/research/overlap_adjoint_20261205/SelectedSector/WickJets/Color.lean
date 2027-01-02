import WickJets.Scalar
import GroupedPaths.LiftKernel

/-! Keep the operator norm through the ordered color multiplication. Coordinate extraction is contractive in this norm. -/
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
open scoped ContDiff
variable {w : E} {A B : ℝ} {f g : E → Mat3}

theorem priced.color (hf : priced K w A 1 f) (hg : priced K w B 1 g) :
    priced K w (A+B) 1 (fun a => f a * g a) := by
  refine ⟨hf.1.mul hg.1,fun m hm => ?_⟩
  have hn : (m : WithTop ℕ∞) ≤ K := by exact_mod_cast hm
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 w hn).trans ?_
  rw [mul_one,add_pow]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := hf.2 i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm)
  have k := hg.2 (m-i) ((Nat.sub_le _ _).trans hm)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (m.choose i))) k
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans h))).trans_eq
    (by ring)

theorem priced.adj (hf : priced K w A 1 f) : priced K w A 1 (fun a => star (f a)) := by
  let L : Mat3 ≃ₗᵢ[ℝ] Mat3 :=
    { (starL' ℝ : Mat3 ≃L[ℝ] Mat3).toLinearEquiv with norm_map' := fun a => norm_star a }
  exact hf.isometry L

theorem priced.entry (hf : priced K w A 1 f) (i j : Fin 3) :
    priced K w A 1 (fun a => f a i j) := by
  let L : Mat3 →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).mkContinuous 1
    (fun v => by rw [one_mul]; exact matrixEntryL2Bound v i j)
  have small : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one
    (fun v => by rw [one_mul]; exact matrixEntryL2Bound v i j)
  change priced K w A 1 (L ∘ f)
  refine ⟨L.contDiff.comp hf.1,fun m hm => ?_⟩
  have hn : (m : WithTop ℕ∞) ≤ K := by exact_mod_cast hm
  exact (L.norm_iteratedFDeriv_comp_left hf.1.contDiffAt hn).trans
    ((mul_le_of_le_one_left (norm_nonneg _) small).trans (hf.2 m hm))

end
end XuGap.WickJets
#print axioms XuGap.WickJets.priced.color
#print axioms XuGap.WickJets.priced.adj
#print axioms XuGap.WickJets.priced.entry
