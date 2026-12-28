import D4Bridge.RawIdentity

/-! Summing the compact readings yields the exact native identity
with the raised derivative on the test in each term. -/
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

variable (C : MultipletChart Z F)

theorem collect_terms {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (X D : Fin 4 → Fin 4 → HookFn →ₗ[ℝ] Y) (c : ℝ) (f : Transpose.Array3 HookFn) :
    (∑ i, ∑ j, ∑ k, (X j k (hookSign i • hookD i (f i j k)) +
      c • D i j (hookSign k • hookD k (f i j k)))) =
      (∑ j, ∑ k, X j k (∑ i, hookSign i • hookD i (f i j k))) +
      c • (∑ i, ∑ j, D i j (∑ k, hookSign k • hookD k (f i j k))) := by
  simp only [Finset.sum_add_distrib,map_sum,Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem measured_identity (κ : ℝ) (f : Transpose.Array3 HookFn) (h : IsHook f)
    (hf : ∀ j k l, HasCompactSupport (f j k l).val) :
    (∑ j, ∑ k, ∑ l, tensorWeight j k l •
        Z.fields.tensors (stressLabel C κ) (j,k,l) (f j k l)) =
      (∑ k, ∑ l, stressForm C κ k l (∑ j, hookSign j • hookD j (f j k l))) +
      D1.coeff true κ • (∑ j, ∑ k,
        dualDivergence (axialForm C) j k (∑ l, hookSign l • hookD l (f j k l))) := by
  simp_rw [fun i j k => stress_tested C κ i j k _ (hf i j k)]
  rw [projection_pair C _ κ f h hf]
  simp_rw [fun i j k => weighted_raw C κ i j k _ (hf i j k)]
  exact collect_terms (stressForm C κ) (dualDivergence (axialForm C)) (D1.coeff true κ) f

#print axioms XuGap.NativeSchwartz.collect_terms
#print axioms XuGap.NativeSchwartz.measured_identity
end XuGap.NativeSchwartz
