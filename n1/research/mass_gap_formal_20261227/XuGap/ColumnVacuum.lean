import XuGap.ColumnWindow
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Vacuum control for a fixed regularization in scaled units

Only convergence at each fixed energy is needed. The bound for
dominated convergence is allowed to depend on the chosen test.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {F : Filter ι} {Ω : H}

theorem UniformOrbit.vacuum (T : UniformOrbit ι (H →L[ℂ] H))
    (t : ℝ) (h : ∀ j, Tendsto (fun i => T.block i j t Ω) F (𝓝 0)) :
    Tendsto (fun i => T.full i t Ω) F (𝓝 0) := by
  have he (i : ι) : T.full i t Ω = ∑' j, T.block i j t Ω :=
    (ContinuousLinearMap.apply ℂ H Ω).map_tsum
      (T.sum_cost.of_norm_bounded T.cost (f := fun j => T.block i j t) (fun j => T.point i j t))
  simp_rw [he]
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun i j => T.block i j t Ω) (g := fun _ => 0)
    (T.sum_cost.mul_right ‖Ω‖) h (Eventually.of_forall
      (fun i j => (T.block i j t).le_of_opNorm_le (T.point i j t) Ω))
  simpa only [tsum_zero] using ht

variable {D : Type*} [AddCommGroup D] [Module ℂ D] {m : ℕ} {C : ℝ}
  {E : EnergyPieces D H} {S T : TimeField E m C} {f : TimeTest}

theorem TimeAverageOf.vacuum_bound (h : TimeAverageOf S T f) (t : ℝ) {j : ℕ}
    {v : ℝ} (hv : ∀ a, ‖T.block j 0 a Ω‖ ≤ v) :
    ‖S.block j 0 t Ω‖ ≤ (∫ a, ‖f a‖) * v := by
  have hi : Integrable (fun a => f a • T.block j 0 (a+t)) :=
    smear_integrable volume f ((T.cont j 0).comp (continuous_id.add continuous_const))
      (U := fun a => T.block j 0 (a+t)) (fun a => T.point j 0 (a+t))
  let L := ContinuousLinearMap.apply ℂ H Ω
  rw [h.translate]
  change ‖L (∫ a, f a • T.block j 0 (a+t))‖ ≤ _
  rw [← L.integral_comp_comm hi, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (f.integrable.norm.mul_const v)
  filter_upwards with a
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (hv _) (norm_nonneg _)

def FixedVacuumBound {R : ι → EnergyPieces D H} (A : ∀ i, TimeField (R i) m C)
    (Ω : H) (F : Filter ι) : Prop :=
  ∀ j, ∃ v : ι → ℝ, Tendsto v F (𝓝 0) ∧ ∀ i t, ‖(A i).block j 0 t Ω‖ ≤ v i

variable {R : ι → EnergyPieces D H} {A B : ∀ i, TimeField (R i) m C}

theorem smoothed_vacuum (h : ∀ i, TimeAverageOf (A i) (B i) f) (hc : 0 ≤ C)
    (v : FixedVacuumBound B Ω F) (t : ℝ) :
    Tendsto (fun i => (prepareOrbit h hc).full i t Ω) F (𝓝 0) := by
  apply UniformOrbit.vacuum
  intro j
  obtain ⟨b,hb,he⟩ := v j
  have ht := hb.const_mul (∫ s, ‖f s‖)
  rw [mul_zero] at ht
  exact squeeze_zero_norm (fun i => (h i).vacuum_bound t (he i)) ht

omit [CompleteSpace H] in
theorem finite_vacuum {r : ℝ} (c : ShortShift r →₀ ℂ) {z : ι → ShortShift r → H}
    (h : ∀ t, Tendsto (fun i => z i t) F (𝓝 0)) :
    Tendsto (fun i => ∑ t ∈ c.support, star (c t) • z i t) F (𝓝 0) := by
  simpa only [smul_zero, Finset.sum_const_zero] using
    tendsto_finset_sum c.support (fun t _ => (h t).const_smul (star (c t)))

#print axioms XuGap.UniformOrbit.vacuum
#print axioms XuGap.TimeAverageOf.vacuum_bound
#print axioms XuGap.smoothed_vacuum
#print axioms XuGap.finite_vacuum

end XuGap
