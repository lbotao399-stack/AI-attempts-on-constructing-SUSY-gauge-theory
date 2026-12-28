import CapExtend

/-!
# Convergence in angular measure from the integrated directional error
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    {D : SphereModes A} {z : Z} {R : SpinSlots 1 5 →ₗ[ℂ] V}

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E]

theorem measure_small_error {f : ℝ → Momentum → E} {r : ℝ → Momentum → ℝ}
    (a : Tendsto (fun t => ∫ w, r t w ∂direction_law) atTop (𝓝 0))
    (b : ∀ᶠ t in atTop, Integrable (r t) direction_law ∧
        ∀ᵐ w ∂direction_law, ‖f t w‖ ≤ r t w) :
    TendstoInMeasure direction_law f atTop (fun _ => 0) := by
  letI := direction_prob
  rw [tendstoInMeasure_iff_norm]
  intro ε he
  have z := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (a.div_const ε)
  simp only [Function.comp_def,zero_div,ENNReal.ofReal_zero] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (Eventually.of_forall (fun _ => zero_le _)) ?_
  filter_upwards [b] with t ht
  have nn : 0 ≤ᶠ[ae direction_law] r t :=
    ht.2.mono fun w hw => (norm_nonneg _).trans hw
  have h := mul_meas_ge_le_integral_of_nonneg nn ht.1 ε
  have e := (le_div_iff₀' he).mpr h
  have k := ENNReal.ofReal_le_ofReal e
  rw [ofReal_measureReal] at k
  refine (measure_mono_ae ?_).trans k
  filter_upwards [ht.2] with w hw
  simp only [mem_setOf_eq,sub_zero]
  exact fun h' => h'.trans hw

variable [NormedSpace ℂ E] {n : ℕ}
    {u : ℝ → Momentum → E} {c : Fin n → ℝ → Momentum → ℂ} {v : Fin n → E}

theorem angular_in_measure (h : angular_error u c v) :
    TendstoInMeasure direction_law
      (fun t w => u t (spatial_reflection w) - ∑ i, c i t (spatial_reflection w) • v i)
      atTop (fun _ => 0) := by
  obtain ⟨r,a,b⟩ := h
  have e := measure_small_error (f := fun t w => u t w - ∑ i, c i t w • v i) a b
  have mp : MeasurePreserving spatial_reflection direction_law direction_law :=
    ⟨spatial_reflection.continuous.measurable,direction_invariant _⟩
  rw [tendstoInMeasure_iff_norm] at e ⊢
  intro ε he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (e ε he)
    (fun _ => zero_le _) ?_
  intro t
  exact mp.measure_preimage_le _

#print axioms XuGap.EnergyUnits.measure_small_error
#print axioms XuGap.EnergyUnits.angular_in_measure

end EnergyUnits
end XuGap
