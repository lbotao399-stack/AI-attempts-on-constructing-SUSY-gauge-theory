import CapMeasure

/-!
# Common subsequences for the two polar rows from the angular bounds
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

variable (W : ∀ i, DescendantWord C φ l (components z) i)

def polar_residual (W : ∀ i, DescendantWord C φ l (components z) i)
    (d t : ℝ) (w : Momentum) : Op H :=
  separated_mixed C (F.rayCurrent (components (bar z))) φ (ordered_coordinates t w) d -
    C.full (l (polar_series W t w)) d

def row_residual (W : ∀ i, DescendantWord C φ l (components z) i)
    (i : Fin 2) (d t : ℝ) (w : Momentum) : Op H :=
  angular_mixed C (F.polarA (components z) i (components z)) φ d t (spatial_reflection w) -
    ∑ k, (W i).c k t (spatial_reflection w) • C.full (l ((W i).v k)) d

theorem polar_rows (d t : ℝ) {w : Momentum} (hw : w ∈ upper_cap) :
    polar_residual W d t w =
      ∑ i, components (bar z) i • row_residual W i d t w := by
  have ht : 0 < (ordered_coordinates t w).1 := by
    rw [ordered_components]
    exact mul_pos (Real.exp_pos _) hw.2
  rw [polar_residual,polar_mixed C φ z ht.ne']
  simp only [row_residual,polar_series,angular_mixed,upper_position t hw.2,
    smul_sub,Finset.sum_sub_distrib,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]

theorem polar_subsequences {d : ℝ} (hd : 0 ≤ d) (p : Op H →L[ℂ] ℂ) :
    upper_subsequences (fun t w => p (polar_residual W d t w)) := by
  intro L' _ _ h
  have a (i : Fin 2) : TendstoInMeasure direction_law
      (row_residual W i d) atTop (fun _ => 0) :=
    angular_in_measure ((W i).wilson d hd)
  have u : TendstoInMeasure direction_law (row_residual W 0 d) L' (fun _ => 0) :=
    fun ε hε => (a 0 ε hε).mono_left h
  obtain ⟨s,hs,b⟩ := u.exists_seq_tendsto_ae'
  have v : TendstoInMeasure direction_law
      (fun n => row_residual W 1 d (s n)) atTop (fun _ => 0) :=
    fun ε hε => (a 1 ε hε).comp (hs.mono_right h)
  obtain ⟨k,hk,c⟩ := v.exists_seq_tendsto_ae
  refine ⟨s ∘ k,hs.comp hk.tendsto_atTop,?_⟩
  filter_upwards [b,c] with w h₀ h₁
  intro hw
  have z₀ := (h₀.comp hk.tendsto_atTop).const_smul (components (bar z) 0)
  have z₁ := h₁.const_smul (components (bar z) 1)
  have r := (p.continuous.tendsto _).comp (z₀.add z₁)
  simpa only [Function.comp_def,polar_rows W _ _ hw,Fin.sum_univ_two,
    smul_zero,add_zero,map_zero] using r

#print axioms XuGap.EnergyUnits.polar_rows
#print axioms XuGap.EnergyUnits.polar_subsequences

end EnergyUnits
end XuGap
