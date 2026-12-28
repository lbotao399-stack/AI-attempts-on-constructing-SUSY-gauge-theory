import CapReadings

/-!
# Recover the tested ordered product and its angular samples without separate pointwise limits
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

def tested_order (W : ∀ i, DescendantWord C φ l (components z) i) : Prop :=
  ∀ j : BandTest H, ∀ w ∈ upper_cap,
    Tendsto (fun t => j.probe true (polar_residual W j.d t w)) atTop (𝓝 0)

section positive
variable [MeasurableSpace L] {B : SpinKinematics Z₀.action} (T : SpinMultiplet C B R)
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {N : ArcWilson C l true (first_integral C φ)}
    {M : ArcWilson C l false (second_integral C R φ z)}

include T in
theorem tested_order_from_arcs (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (hz : det z (perp z) = 1)
    (r : regular_arcs N M) (md : finite_modes D W) : tested_order W := by
  intro j w hw
  have b := (ordered_profile (P := P) N M T q same h hz r j).sub (local_profile W md j)
  have h₀ : cap_profile (fun t u => j.probe true (polar_residual W j.d t u)) := by
    refine b.congr ?_
    intro u _
    filter_upwards with t
    rw [polar_residual,map_sub]
    rfl
  exact h₀.everywhere (polar_subsequences W j.nonneg _) hw

end positive

theorem tested_arc_limit (h : tested_order W) (j : BandTest H) (a : SphereArc) :
    Tendsto (fun t => arc_U_read C φ z a j t -
      polar_test C l j (polar_difference W t a)) atTop (𝓝 0) := by
  have left := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have right := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have e := (h j (a.w 1) ⟨a.unit 1 right,a.upper 1 right⟩).sub
    (h j (a.w 0) ⟨a.unit 0 left,a.upper 0 left⟩)
  rw [sub_zero] at e
  apply e.congr'
  filter_upwards with t
  simp only [polar_residual,arc_U_read,SphereArc.point,polar_difference,polar_test,
    LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,map_sub,Pi.sub_apply]
  abel

theorem tested_sample_limit (h : tested_order W) (D : SphereModes A) (j : BandTest H) (x : A) :
    Tendsto (fun t => read_U C φ D z x j t -
      polar_test C l j (D.sample (polar_difference W t) x)) atTop (𝓝 0) := by
  have e := tendsto_finset_sum (D.weights x).support fun a _ =>
    (tested_arc_limit W h j a).const_smul (D.weights x a)
  simpa only [read_U,SphereModes.sample_apply,smul_zero,Finset.sum_const_zero,smul_sub,
    Finset.sum_sub_distrib,map_sum,map_smul] using e

theorem tested_direction_limit (h : tested_order W) (m : finite_modes D W)
    (j : BandTest H) {w : Momentum} (hw : ‖w‖ = 1) :
    Tendsto (fun t => polar_test C l j (polar_series W t w) -
      (polar_test C l j (polar_average W t) + read_U C φ D z (D.ev w) j t)) atTop (𝓝 0) := by
  have k := (tested_sample_limit W h D j (D.ev w)).neg
  rw [neg_zero] at k
  apply k.congr'
  filter_upwards [polar_recovery W m] with t ht
  rw [ht w hw,map_add]
  abel

#print axioms XuGap.EnergyUnits.tested_order_from_arcs
#print axioms XuGap.EnergyUnits.tested_arc_limit
#print axioms XuGap.EnergyUnits.tested_sample_limit
#print axioms XuGap.EnergyUnits.tested_direction_limit

end EnergyUnits
end XuGap
